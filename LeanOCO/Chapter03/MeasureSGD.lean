module

public import LeanOCO.Chapter03.SGD
public import LeanOCO.Chapter06.Bandit

/-!
# Stochastic gradient descent on a probability space

Theorem 3.4 with an arbitrary probability law on the trajectories.
We use the weak form of conditional unbiasedness from Chapter 6, tested
only against the displacement from a fixed comparator. The one-step
inequality retains the realized squared norm until integration.
-/

@[expose] public section

namespace LeanOCO.Chapter03

open MeasureTheory Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {K : Set E} {T : ℕ} {D G : ℝ} {f : E → ℝ} {grad : E → E}
variable {x g : Ω → ℕ → E}

/-- Algorithm 9 against any fixed comparator. No independence between rounds
or almost sure bound on the size of individual draws is required. -/
theorem sgd_measure_bound {u : E}
    (run : ∀ᵐ ω ∂P, IsOGDRun K T (ogdRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hunb : ∀ t < T, Chapter06.UnbiasedAt P (fun ω => x ω t) (fun ω => g ω t)
      (fun ω => grad (x ω t)))
    (hi : Integrable (fun ω => f (sgdAverage T (x ω))) P)
    (he : ∀ t < T, Integrable (fun ω =>
      inner ℝ (g ω t - grad (x ω t)) (x ω t - u)) P)
    (hs : ∀ t < T, Integrable (fun ω => ‖g ω t‖ ^ 2) P)
    (hg : ∀ t < T, (∫ ω, ‖g ω t‖ ^ 2 ∂P) ≤ G ^ 2) (hu : u ∈ K) :
    (∫ ω, f (sgdAverage T (x ω)) ∂P) ≤ f u + 3 * G * D / (2 * Real.sqrt T) := by
  let err := fun t ω => inner ℝ (g ω t - grad (x ω t)) (x ω t - u)
  let cost := fun t ω => ogdRate D G t * ‖g ω t‖ ^ 2
  have ie (t : ℕ) (ht : t ∈ range T) : Integrable (err t) P := he t (mem_range.mp ht)
  have ic (t : ℕ) (ht : t ∈ range T) : Integrable (cost t) P :=
    (hs t (mem_range.mp ht)).const_mul _
  have hzero : (∫ ω, ∑ t ∈ range T, err t ω ∂P) = 0 := by
    rw [integral_finsetSum _ ie]
    apply sum_eq_zero
    intro t ht
    exact hunb t (mem_range.mp ht) (fun y => y - u)
      (continuous_id.sub continuous_const) (ie t ht)
  have hcost : (∫ ω, ∑ t ∈ range T, cost t ω ∂P) ≤ 2 * D * G * Real.sqrt T := by
    rw [integral_finsetSum _ ic]
    refine le_trans (sum_le_sum ?_) (sum_steps_le hD hG T)
    intro t ht
    unfold cost
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hg t (mem_range.mp ht)) (by unfold ogdRate; positivity)
  have hpath : ∀ᵐ ω ∂P,
      2 * (T * (f (sgdAverage T (x ω)) - f u) + ∑ t ∈ range T, err t ω) ≤
        D * G * Real.sqrt T + ∑ t ∈ range T, cost t ω := by
    filter_upwards [run] with ω hr
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2))
      (hr.linear_second_moment hf.1 hD hG hd hu)
    have hj := jensen_gap (x := x ω) hf hT (fun t ht => hr.mem t ht.le) u
    refine le_trans (add_le_add hj (le_refl (∑ t ∈ range T, err t ω))) ?_
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t ht
    have h := hsub (x ω t) (hr.mem t (mem_range.mp ht).le) u hu
    rw [show u - x ω t = -(x ω t - u) by abel, inner_neg_right] at h
    unfold err
    rw [inner_sub_left]
    linarith only [h]
  have igap : Integrable (fun ω => (T : ℝ) * (f (sgdAverage T (x ω)) - f u)) P :=
    (hi.sub (integrable_const (f u))).const_mul _
  have il : Integrable (fun ω => 2 * (T * (f (sgdAverage T (x ω)) - f u) +
      ∑ t ∈ range T, err t ω)) P :=
    (igap.add (integrable_finsetSum _ ie)).const_mul _
  have ir : Integrable (fun ω => D * G * Real.sqrt T + ∑ t ∈ range T, cost t ω) P :=
    (integrable_const _).add (integrable_finsetSum _ ic)
  have hm := integral_mono_ae il ir hpath
  rw [integral_const_mul, integral_add igap (integrable_finsetSum _ ie),
    integral_const_mul, integral_sub hi (integrable_const (f u)), hzero,
    integral_add (integrable_const _) (integrable_finsetSum _ ic)] at hm
  simp only [integral_const, probReal_univ, one_smul] at hm
  have hc : (T : ℝ) * (3 * G * D / (2 * Real.sqrt T)) = 3 / 2 * D * G * Real.sqrt T := by
    field_simp
    rw [Real.sq_sqrt (show 0 ≤ (T : ℝ) by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (T : ℝ) by positivity)
  rw [mul_add, hc]
  linarith only [hm, hcost]

/-- Theorem 3.4 with the infimum of the objective over the feasible set. -/
theorem sgd_measure_bound_best (hne : K.Nonempty)
    (run : ∀ᵐ ω ∂P, IsOGDRun K T (ogdRate D G) (x ω) (g ω))
    (hf : ConvexOn ℝ K f) (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hsub : ∀ y ∈ K, ∀ z ∈ K, f y + inner ℝ (grad y) (z - y) ≤ f z)
    (hunb : ∀ t < T, Chapter06.UnbiasedAt P (fun ω => x ω t) (fun ω => g ω t)
      (fun ω => grad (x ω t)))
    (hi : Integrable (fun ω => f (sgdAverage T (x ω))) P)
    (he : ∀ t < T, ∀ u ∈ K, Integrable (fun ω =>
      inner ℝ (g ω t - grad (x ω t)) (x ω t - u)) P)
    (hs : ∀ t < T, Integrable (fun ω => ‖g ω t‖ ^ 2) P)
    (hg : ∀ t < T, (∫ ω, ‖g ω t‖ ^ 2 ∂P) ≤ G ^ 2) :
    (∫ ω, f (sgdAverage T (x ω)) ∂P) ≤
      (⨅ z : K, f z.val) + 3 * G * D / (2 * Real.sqrt T) := by
  let _ : Nonempty K := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro z
  exact sub_le_iff_le_add.mpr (sgd_measure_bound run hf hD hG hT hd hsub hunb hi
    (fun t ht => he t ht z.val z.property) hs hg z.property)

end LeanOCO.Chapter03
