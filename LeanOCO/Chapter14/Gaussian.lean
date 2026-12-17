module

public import LeanOCO.Chapter05.GaussianMoment

/-!
# Gaussian comparison for Chapter 14

The two Gaussian identities used in the proof of Theorem 14.9. We work with
Mathlib's standard Gaussian on an arbitrary finite-dimensional real inner
product space. The two draws in the proof have the product distribution.
-/

@[expose] public section

namespace LeanOCO.Chapter14

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Adding independent scaled standard Gaussians adds their variances.
The choice of negative second scale gives the difference used in (14.4). -/
theorem gaussian_pair_law (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (a b : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun z : E × E ↦ a • z.1 + b • z.2) =
    (stdGaussian E).map (Real.sqrt (a ^ 2 + b ^ 2) • ·) := by
  apply Measure.ext_of_charFun
  funext t
  have h (u : ℝ) : charFun (stdGaussian E) (u • t) =
      Complex.exp (-(u : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 / 2) := by
    rw [charFun_stdGaussian, norm_smul, Real.norm_eq_abs, ← Complex.ofReal_pow,
      mul_pow, sq_abs, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, neg_mul]
  rw [charFun_map_smul]
  calc
    _ = charFun (stdGaussian E) (a • t) * charFun (stdGaussian E) (b • t) := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
        charFun_apply, charFun_apply, ← integral_prod_mul]
      simp_rw [inner_add_left, real_inner_smul_left, real_inner_smul_right,
        Complex.ofReal_add, add_mul, Complex.exp_add]
    _ = _ := by
      rw [h, h, h, ← Complex.exp_add, ← Complex.ofReal_pow (Real.sqrt _),
        Real.sq_sqrt (by positivity), Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
      congr 1
      ring

/-- The expectation identity for the two perturbed potentials. -/
theorem gaussian_pair (a b : ℝ) (f : E → ℝ) (hf : Continuous f) :
    (∫ z : E × E, f (a • z.1 + b • z.2) ∂(stdGaussian E).prod (stdGaussian E)) =
      ∫ g, f (Real.sqrt (a ^ 2 + b ^ 2) • g) ∂stdGaussian E := by
  have h := congrArg (fun μ : Measure E ↦ ∫ x, f x ∂μ) (gaussian_pair_law E a b)
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_map (by fun_prop) hf.aestronglyMeasurable] at h
  exact h

private theorem positive_part_integral :
    (∫ u : ℝ, (Set.Ioi 0).indicator id u ∂gaussianReal 0 1) =
      (Real.sqrt (2 * Real.pi))⁻¹ := by
  have h : (∫ u : ℝ in Set.Ioi 0, u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [integral_mul_cexp_neg_mul_sq (by norm_num : 0 < (1 / 2 : ℂ).re)]
    norm_num
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, ← Set.indicator_mul_right]
  rw [integral_indicator measurableSet_Ioi]
  have hpdf (u : ℝ) : gaussianPDFReal 0 1 u * id u =
      (Real.sqrt (2 * Real.pi))⁻¹ * (u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, id_eq]
    rw [show -(u ^ 2) / 2 = -(1 / 2 : ℝ) * u ^ 2 by ring]
    ring
  simp_rw [hpdf]
  rw [integral_const_mul, h, mul_one]

/-- Mean absolute value of a scalar standard Gaussian. -/
theorem gaussian_real_abs :
    (∫ u : ℝ, |u| ∂gaussianReal 0 1) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hi : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.integrable_id
  have h (u : ℝ) : |u| = 2 * (Set.Ioi 0).indicator id u - id u := by
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), abs_of_pos hu, id_eq]
      ring
    · rw [Set.indicator_of_notMem (by exact hu : u ∉ Set.Ioi 0), abs_of_nonpos (le_of_not_gt hu),
        id_eq]
      ring
  simp_rw [h]
  rw [integral_sub ((hi.indicator measurableSet_Ioi).const_mul 2) hi,
    integral_const_mul, positive_part_integral]
  simp [id_eq]

/-- Projecting a standard Gaussian on a fixed vector has the law of the
scalar standard normal times the norm of that vector. -/
theorem gaussian_inner_law (x : E) :
    (stdGaussian E).map (fun g ↦ ⟪g, x⟫) = (gaussianReal 0 1).map (‖x‖ * ·) := by
  apply Measure.ext_of_charFun
  funext t
  have h : charFun ((stdGaussian E).map (fun g ↦ ⟪g, x⟫)) t =
      charFun (stdGaussian E) (t • x) := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply]
    simp only [real_inner_smul_right, Complex.ofReal_mul]
  rw [h, charFun_stdGaussian, charFun_map_mul, charFun_gaussianReal, norm_smul,
    Real.norm_eq_abs, ← Complex.ofReal_pow, mul_pow, sq_abs]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_zero,
    NNReal.coe_one, Complex.ofReal_one]
  congr 1
  ring

/-- Exact mean absolute projection used in the Gaussian comparison. -/
theorem gaussian_abs_inner (x : E) :
    (∫ g, |⟪g, x⟫| ∂stdGaussian E) = Real.sqrt (2 / Real.pi) * ‖x‖ := by
  have h := congrArg (fun μ : Measure ℝ ↦ ∫ u, |u| ∂μ) (gaussian_inner_law x)
  change (∫ u, |u| ∂(stdGaussian E).map (fun g ↦ ⟪g, x⟫)) =
      ∫ u, |u| ∂(gaussianReal 0 1).map (‖x‖ * ·) at h
  rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at h
  simp_rw [abs_mul, abs_norm, integral_const_mul, gaussian_real_abs] at h
  rw [h, mul_comm ‖x‖]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- The comparison needs only the elementary lower bound 1/2. -/
theorem half_norm_le_gaussian_abs (x : E) :
    ‖x‖ / 2 ≤ ∫ g, |⟪g, x⟫| ∂stdGaussian E := by
  rw [gaussian_abs_inner, mul_comm, div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ Real.pi_pos]
  linarith [Real.pi_le_four]

end LeanOCO.Chapter14
