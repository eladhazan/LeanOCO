module

public import LeanOCO.Chapter04.EWOO
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The first-round endpoint of Theorem 4.4

The choice δ = 1/T in the contraction argument requires T ≥ 2. At T = 1
the displayed right-hand side for α = 1 is 2. Every feasible first play
in the following full-dimensional simplex admits a continuous convex
1-exp-concave loss with regret strictly greater than 2.
-/

@[expose] public section

namespace LeanOCO.Chapter04

open MeasureTheory Finset

/-- The simplex spanned by the origin and the sixteen coordinate vectors. -/
def firstRoundDomain : Set (Fin 16 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ 1}

theorem firstRound_convex : Convex ℝ firstRoundDomain := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by simpa using hab)

private theorem firstRound_sum_continuous : Continuous (fun x : Fin 16 → ℝ => ∑ i, x i) :=
  continuous_finsetSum _ (fun i _ => continuous_apply i)

theorem firstRound_compact : IsCompact firstRoundDomain := by
  have he : firstRoundDomain =
      (⋂ i, {x : Fin 16 → ℝ | 0 ≤ x i}) ∩ {x | (∑ i, x i) ≤ 1} := by
    ext x
    simp [firstRoundDomain]
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin 16 → ℝ)) (b := 1)) ?_ ?_
  · rw [he]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_le firstRound_sum_continuous continuous_const)
  · intro x hx
    exact ⟨hx.1, fun i => (single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)).trans hx.2⟩

theorem firstRound_interior : (interior firstRoundDomain).Nonempty := by
  let V := (⋂ i, {x : Fin 16 → ℝ | 0 < x i}) ∩ {x | (∑ i, x i) < 1}
  have ho : IsOpen V :=
    (isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))).inter
      (isOpen_lt firstRound_sum_continuous continuous_const)
  have hs : V ⊆ firstRoundDomain := by
    intro x hx
    exact ⟨fun i => (show 0 < x i from Set.mem_iInter.mp hx.1 i).le, hx.2.le⟩
  refine ⟨fun _ => 1 / 32, interior_maximal hs ho ?_⟩
  norm_num [V]

theorem firstRound_volume_pos (μ : Measure (Fin 16 → ℝ)) [μ.IsAddHaarMeasure] :
    0 < μ.real firstRoundDomain :=
  ENNReal.toReal_pos (μ.measure_pos_of_nonempty_interior firstRound_interior).ne'
    firstRound_compact.measure_lt_top.ne

/-- The transformed loss is a positive affine coordinate on the simplex. -/
noncomputable def coordinateLoss (i : Fin 16) (z : Fin 16 → ℝ) : ℝ :=
  -Real.log (1 / 16 + z i)

private theorem coord_pos (i : Fin 16) {x : Fin 16 → ℝ} (hx : x ∈ firstRoundDomain) :
    0 < 1 / 16 + x i := add_pos_of_pos_of_nonneg (by norm_num) (hx.1 i)

private theorem coord_affine (i : Fin 16) (x y : Fin 16 → ℝ) {a b : ℝ} (hab : a + b = 1) :
    1 / 16 + (a • x + b • y) i = a * (1 / 16 + x i) + b * (1 / 16 + y i) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [hab]

theorem coordinateLoss_continuous (i : Fin 16) :
    ContinuousOn (coordinateLoss i) firstRoundDomain :=
  ((continuous_const.add (continuous_apply i)).continuousOn.log
    (fun _ hx => (coord_pos i hx).ne')).neg

theorem coordinateLoss_convex (i : Fin 16) : ConvexOn ℝ firstRoundDomain (coordinateLoss i) := by
  refine ⟨firstRound_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (coord_pos i hx) (coord_pos i hy) ha hb hab
  simp only [smul_eq_mul] at h
  simp only [coordinateLoss, smul_eq_mul, coord_affine i x y hab]
  linarith only [h]

theorem coordinateLoss_expConcave (i : Fin 16) :
    ExpConcaveOn firstRoundDomain 1 (coordinateLoss i) := by
  refine ⟨firstRound_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  have h (z : Fin 16 → ℝ) (hz : z ∈ firstRoundDomain) :
      Real.exp (-1 * coordinateLoss i z) = 1 / 16 + z i := by
    rw [coordinateLoss, neg_mul_neg, one_mul, Real.exp_log (coord_pos i hz)]
  dsimp only
  rw [h x hx, h y hy, h _ (firstRound_convex hx hy ha hb hab), coord_affine i x y hab]
  exact le_rfl

/-- Every feasible play has a coordinate at most 1/16. On that coordinate
the ratio of the best transformed loss to the played one is at least 17/2. -/
theorem firstRound_counterexample {x : Fin 16 → ℝ} (hx : x ∈ firstRoundDomain) :
    ∃ f : (Fin 16 → ℝ) → ℝ, ContinuousOn f firstRoundDomain ∧
      ConvexOn ℝ firstRoundDomain f ∧ ExpConcaveOn firstRoundDomain 1 f ∧
      ∃ u ∈ firstRoundDomain, 2 < f x - f u := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≤ 1 / 16 := by
    by_contra! h
    have H := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin 16)).Nonempty)
      (fun i _ => h i)
    norm_num at H
    exact (not_lt_of_ge hx.2) H
  let u : Fin 16 → ℝ := Pi.single i 1
  have hu : u ∈ firstRoundDomain := by
    refine ⟨show 0 ≤ u from Pi.single_nonneg.mpr zero_le_one, ?_⟩
    simp [u, Pi.single_apply]
  refine ⟨coordinateLoss i, coordinateLoss_continuous i, coordinateLoss_convex i,
    coordinateLoss_expConcave i, u, hu, ?_⟩
  have he : Real.exp 2 < 17 / 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hratio : 17 / 2 ≤ (1 / 16 + u i) / (1 / 16 + x i) := by
    rw [le_div_iff₀ (coord_pos i hx), show u i = 1 from Pi.single_eq_same i 1]
    linarith only [hi]
  unfold coordinateLoss
  rw [neg_sub_neg, ← Real.log_div (coord_pos i hu).ne' (coord_pos i hx).ne']
  exact (Real.lt_log_iff_exp_lt (div_pos (coord_pos i hu) (coord_pos i hx))).mpr (he.trans_le hratio)

/-- The first prediction of Algorithm 11 depends only on the feasible set
and its reference measure. One fixed loss suffices to violate the T=1 bound. -/
theorem ewoo_firstRound_counterexample (μ : Measure (Fin 16 → ℝ)) [μ.IsAddHaarMeasure] :
    ∃ f : ℕ → (Fin 16 → ℝ) → ℝ, (∀ t < 1, ContinuousOn (f t) firstRoundDomain) ∧
      (∀ t < 1, ConvexOn ℝ firstRoundDomain (f t)) ∧
      (∀ t < 1, ExpConcaveOn firstRoundDomain 1 (f t)) ∧
      ∃ u ∈ firstRoundDomain, (Module.finrank ℝ (Fin 16 → ℝ) : ℝ) / 1 * Real.log 1 + 2 / 1 <
        ∑ t ∈ range 1, (f t (ewoo μ firstRoundDomain 1 f t) - f t u) := by
  have hx := ewoo_mem μ firstRound_compact firstRound_convex (firstRound_volume_pos μ)
    (f := fun _ _ => 0) (T := 0) (fun _ _ => continuousOn_const) 1
  obtain ⟨f, hc, hv, he, u, hu, h⟩ := firstRound_counterexample hx
  refine ⟨fun _ => f, fun _ _ => hc, fun _ _ => hv, fun _ _ => he, u, hu, ?_⟩
  have hw : ewooWeight 1 (fun _ => f) 0 = ewooWeight 1 (fun _ _ => 0) 0 := by
    funext z
    simp [ewooWeight]
  simpa [ewoo, hw] using h

end LeanOCO.Chapter04
