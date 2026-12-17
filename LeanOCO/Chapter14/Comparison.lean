module

public import LeanOCO.Chapter14.Gaussian
public import LeanOCO.Chapter14.Potential

/-!
# The Gaussian comparison in §14.5

Condition on the learner's perturbation. Evaluate the two shifted potentials
at opposite assignments of the current and the look-ahead decision, then
average over a new Gaussian. Only the current decision has to be measurable.
The look-ahead decision is chosen pointwise inside the proof.
-/

@[expose] public section

namespace LeanOCO.Chapter14

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {L f : E → ℝ} {G ε σ : ℝ}

/-- Two assignments of feasible points give the absolute inner product. -/
theorem two_perturbations (hK : IsCompact K) (hL : ContinuousOn L K)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (z v : E) :
    (⟪z, x⟫ - L x) + (⟪z, y⟫ - L y) + |⟪v, x - y⟫| ≤
      V K L (z + v) + V K L (z + -v) := by
  have b (u : E) (hu : u ∈ K) (w : E) :=
    le_V hK hL hu (z + w)
  rw [inner_sub_right, ← le_sub_iff_add_le', abs_le]
  constructor
  · have h₁ := b x hx (-v)
    have h₂ := b y hy v
    rw [inner_add_left, inner_neg_left] at h₁
    rw [inner_add_left] at h₂
    linarith
  · have h₁ := b y hy (-v)
    have h₂ := b x hx v
    rw [inner_add_left, inner_neg_left] at h₁
    rw [inner_add_left] at h₂
    linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fix the perturbation z and an approximate oracle response x.
The second Gaussian is used only in the analysis. -/
theorem compare_at (hK : IsCompact K) (hL : ContinuousOn L K)
    (hf : ContinuousOn f K) (hG : 0 ≤ G)
    (hlip : ∀ u ∈ K, ∀ v ∈ K, f u - f v ≤ G * ‖u - v‖)
    (z : E) {x : E} (hx : x ∈ K)
    (horacle : ∀ u ∈ K, L x - ⟪z, x⟫ ≤ L u - ⟪z, u⟫ + ε) :
    f x + V K (L + f) z + V K L z - ε ≤
       (∫ g, V K L (z + (2 * G) • g) ∂stdGaussian E) +
       (∫ g, V K L (z + (-(2 * G)) • g) ∂stdGaussian E) := by
  have hn : K.Nonempty := ⟨x, hx⟩
  obtain ⟨y, hy, hval⟩ := exists_V hK hn (show ContinuousOn (L + f) K from hL.add hf) z
  rw [Pi.add_apply] at hval
  have hopt : V K L z - ε ≤ ⟪z, x⟫ - L x := by
    obtain ⟨u, hu, h⟩ := exists_V hK hn hL z
    linarith [horacle u hu]
  let c := (⟪z, x⟫ - L x) + (⟪z, y⟫ - L y)
  have h2 : 0 ≤ 2 * G := by positivity
  have hi : Integrable (fun g : E => |⟪g, x - y⟫|) (stdGaussian E) :=
    ((show Integrable (id : E → E) (stdGaussian E) from
      IsGaussian.integrable_id).inner_const (𝕜 := ℝ) (x - y)).abs
  calc
    _ ≤ c + (2 * G) * (∫ g, |⟪g, x - y⟫| ∂stdGaussian E) := by
      dsimp [c]
      linarith [hlip x hx y hy,
        mul_le_mul_of_nonneg_left (half_norm_le_gaussian_abs (x - y)) h2]
    _ = ∫ g, (c + (2 * G) * |⟪g, x - y⟫|) ∂stdGaussian E := by
      rw [integral_add (integrable_const c) (hi.const_mul _), integral_const_mul]
      simp
    _ ≤ _ := by
      have hp := integrable_V_add hK hn hL z (2 * G)
      have hm := integrable_V_add hK hn hL z (-(2 * G))
      rw [← integral_add hp hm]
      apply integral_mono ((integrable_const c).add (hi.const_mul _)) (hp.add hm)
      intro g
      simpa only [Pi.add_apply, c, real_inner_smul_left, abs_mul, abs_of_nonneg h2, neg_smul] using
        two_perturbations hK hL hx hy z ((2 * G) • g)

/-- Equation (14.4). Increase the variance in place of observing the next loss. -/
theorem gaussian_comparison (hK : IsCompact K) (hn : K.Nonempty)
    (hL : ContinuousOn L K) (hf : ContinuousOn f K) (hG : 0 ≤ G)
    (hlip : ∀ u ∈ K, ∀ v ∈ K, f u - f v ≤ G * ‖u - v‖)
    {x : E → E} (hx : ∀ g, x g ∈ K)
    (hi : Integrable (fun g => f (x g)) (stdGaussian E))
    (horacle : ∀ g, ∀ u ∈ K, L (x g) - ⟪σ • g, x g⟫ ≤ L u - ⟪σ • g, u⟫ + ε) :
    (∫ g, f (x g) ∂stdGaussian E) + Φ K (L + f) σ + Φ K L σ ≤
      2 * Φ K L (Real.sqrt (σ ^ 2 + 4 * G ^ 2)) + ε := by
  have h₁ := integrable_V hK hn (show ContinuousOn (L + f) K from hL.add hf) σ
  have h₂ := integrable_V hK hn hL σ
  have hp := integrable_V_prod hK hn hL σ (2 * G)
  have hm := integrable_V_prod hK hn hL σ (-(2 * G))
  have h := integral_mono (((hi.add h₁).add h₂).sub' (integrable_const ε))
    (hp.integral_prod_left.add hm.integral_prod_left)
    (fun g => compare_at hK hL hf hG hlip (σ • g) (hx g) (horacle g))
  rw [integral_sub ((hi.add h₁).add h₂) (integrable_const ε),
    integral_add' (hi.add h₁) h₂, integral_add' hi h₁, integral_const,
    integral_add' hp.integral_prod_left hm.integral_prod_left,
    ← integral_prod _ hp, ← integral_prod _ hm,
    gaussian_pair σ (2 * G) (V K L) (continuous_V hK hn hL),
    gaussian_pair σ (-(2 * G)) (V K L) (continuous_V hK hn hL)] at h
  simp only [probReal_univ, one_smul, neg_sq, mul_pow, show (2 : ℝ)^2 = 4 by norm_num] at h
  unfold Φ
  linarith

end LeanOCO.Chapter14
