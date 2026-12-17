module

public import LeanOCO.Chapter14.Gaussian
public import LeanOCO.Chapter14.Potential

/-!
# Finite classes in Chapter 14

Exercise 3. The width of a finite set depends on the logarithm of its
cardinality. This part of the oracle proof is independent of the ambient
dimension. The random variables need not be independent. All
the inner products use the same standard Gaussian.
-/

@[expose] public section

namespace LeanOCO.Chapter14

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Moment generating function of an inner product with the common Gaussian. -/
theorem gaussian_inner_exp (x : E) (t : ℝ) :
    (∫ g, Real.exp (t * ⟪g, x⟫) ∂stdGaussian E) =
      Real.exp ((t * ‖x‖) ^ 2 / 2) := by
  have h := congrArg (fun μ : Measure ℝ ↦ ∫ u, Real.exp (t * u) ∂μ) (gaussian_inner_law x)
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at h
  rw [h]
  simp_rw [← mul_assoc]
  change mgf id (gaussianReal 0 1) (t * ‖x‖) = _
  rw [mgf_id_gaussianReal]
  simp

/-- Exponential bound for every real parameter, including negative parameters
and the case of coincident points. -/
private theorem W_finite_mgf (s : Finset E) (hs : s.Nonempty)
    {D : ℝ} (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ ≤ D) (t : ℝ) :
    t * W (s : Set E) ≤ Real.log s.card + (t * D) ^ 2 / 2 := by
  obtain ⟨x₀, hx₀⟩ := hs
  let μ := stdGaussian E
  let K := (s : Set E)
  have hK : IsCompact K := s.finite_toSet.isCompact
  have hn : K.Nonempty := ⟨x₀, hx₀⟩
  let A := Real.log s.card + (t * D) ^ 2 / 2
  let S := V K (fun _ ↦ 0)
  have hS : Integrable S μ := by
    simpa only [one_smul] using integrable_V hK hn (L := fun _ ↦ 0) continuousOn_const 1
  have hbase : Integrable (fun g : E ↦ ⟪x₀, g⟫) μ :=
    (show Integrable id μ from IsGaussian.integrable_id).const_inner x₀
  let Y := fun x g : E ↦ Real.exp (t * ⟪g, x - x₀⟫)
  have hY (x : E) : Integrable (Y x) μ := by
    by_contra h
    have he : (∫ g, Y x g ∂μ) = 0 := integral_undef h
    exact (Real.exp_ne_zero _) ((gaussian_inner_exp (x - x₀) t).symm.trans he)
  have hsum : Integrable (fun g ↦ ∑ x ∈ s, Y x g) μ :=
    integrable_finsetSum _ (fun x _ ↦ hY x)
  have bound : (∫ g, ∑ x ∈ s, Y x g ∂μ) ≤ Real.exp A := by
    rw [integral_finsetSum _ (fun x _ ↦ hY x)]
    calc
      _ ≤ ∑ _x ∈ s, Real.exp ((t * D) ^ 2 / 2) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [gaussian_inner_exp]
        apply Real.exp_le_exp.mpr
        rw [mul_pow, mul_pow]
        gcongr
        exact hdiam x hx x₀ hx₀
      _ = _ := by
        have hs0 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr ⟨x₀, hx₀⟩
        simp [A, Real.exp_add, Real.exp_log hs0]
  have hpoint (g : E) :
      t * (S g - ⟪x₀, g⟫) - A + 1 ≤ Real.exp (-A) * ∑ x ∈ s, Y x g := by
    obtain ⟨x, hx, he⟩ := exists_V hK hn (L := fun _ ↦ 0) continuousOn_const g
    apply (Real.add_one_le_exp _).trans
    dsimp only [S]
    rw [he, sub_zero, real_inner_comm g x₀, ← inner_sub_right, sub_eq_neg_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun x ↦ Y x g) (fun x _ ↦ (Real.exp_pos _).le) hx)
      (Real.exp_pos _).le
  have hi := (((hS.sub' hbase).const_mul t).sub' (integrable_const A)).add (integrable_const 1)
  have hmono := integral_mono hi (hsum.const_mul (Real.exp (-A))) hpoint
  change (∫ g, t * (S g - ⟪x₀, g⟫) - A + 1 ∂μ) ≤
      ∫ g, Real.exp (-A) * ∑ x ∈ s, Y x g ∂μ at hmono
  rw [integral_add (((hS.sub' hbase).const_mul t).sub' (integrable_const A)) (integrable_const 1),
    integral_sub ((hS.sub' hbase).const_mul t) (integrable_const A),
    integral_const_mul, integral_sub hS hbase, integral_const_mul] at hmono
  have hmean : (∫ g, ⟪x₀, g⟫ ∂μ) = 0 := by
    change (∫ g, ⟪x₀, id g⟫ ∂μ) = 0
    rw [integral_inner (show Integrable id μ from IsGaussian.integrable_id)]
    simp [μ]
  have hw : (∫ g, S g ∂μ) = W K := by simp [S, μ, W, Φ]
  have h := hmono.trans (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, hmean, hw] at h
  simp only [integral_const, probReal_univ, one_smul, sub_zero] at h
  exact sub_nonpos.mp (by linarith only [h] : t * W K - A ≤ 0)

/-- Exercise 3. Bound the width by the diameter times the square root of
twice the natural logarithm of the number of networks. -/
theorem W_finite_le (s : Finset E) (hs : s.Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x-y‖ ≤ D) :
    W (s : Set E) ≤ D * Real.sqrt (2 * Real.log s.card) := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ s.card by
    exact_mod_cast Finset.card_pos.mpr hs)
  have h : discrim (D ^ 2 / 2) (-W (s : Set E)) (Real.log s.card) ≤ 0 := by
    apply discrim_le_zero
    intro t
    linarith only [W_finite_mgf s hs hdiam t]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  unfold discrim at h
  linarith only [h]

end LeanOCO.Chapter14
