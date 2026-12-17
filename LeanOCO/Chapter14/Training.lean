module

public import LeanOCO.Chapter09.NoFreeLunch
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Stochastic gradients for the perturbed training objective

Hazan, *Introduction to Online Convex Optimization*, §14.5, implementation
of the optimization oracle. Write n = t − 1 for the number of past examples.
The perturbation is fixed for the training run. Only the sampled example is
random in the unbiasedness statement. No optimization guarantee is assumed.
-/

@[expose] public section

noncomputable section

namespace LeanOCO.Chapter14.Training

open InnerProductSpace Finset Chapter09

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {n : ℕ} (f : Fin n → E → ℝ) (σ : ℝ) (g x : E)

/-- The perturbed sum of past losses divided by the number of examples. -/
def objective : ℝ :=
  ((∑ i, f i x) - inner ℝ (σ • g) x) / (n : ℝ)

/-- The stochastic gradient obtained from a single training example. -/
def sample (i : Fin n) : E :=
  gradient (f i) x - (σ / n) • g

/-- Averaging the per-example gradients subtracts the perturbation exactly once
from the sum before normalization. -/
theorem mean_sample [NeZero n] :
    ∑ i, (uniform (Fin n)).mass i • sample f σ g x i =
      (n : ℝ)⁻¹ • ((∑ i, gradient (f i) x) - σ • g) := by
  simp only [uniform, Fintype.card_fin, sample]
  rw [← smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (n : ℝ),
    div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0)]

/-- Differentiate the normalized perturbed objective at the current iterate. -/
theorem objective_gradient (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    HasGradientAt (objective f σ g)
      ((n : ℝ)⁻¹ • ((∑ i, gradient (f i) x) - σ • g)) x := by
  have hsum := HasFDerivAt.fun_sum (u := univ) (fun i _ => (hf i).hasGradientAt.hasFDerivAt)
  have hlin := (toDual ℝ E (σ • g)).hasFDerivAt (x := x)
  have h := (hsum.fun_sub hlin).fun_const_smul ((n : ℝ)⁻¹)
  rw [hasGradientAt_iff_hasFDerivAt, map_smulₛₗ, map_sub, map_sum]
  unfold objective
  simpa only [div_eq_inv_mul, smul_eq_mul, toDual_apply_apply, starRingEnd_apply,
    star_trivial] using h

/-- Under uniform sampling the proposed stochastic gradient is unbiased. -/
theorem unbiased [NeZero n] (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    ∑ i, (uniform (Fin n)).mass i • sample f σ g x i =
      gradient (objective f σ g) x := by
  rw [mean_sample, (objective_gradient f σ g x hf).gradient]

omit [CompleteSpace E] in
/-- An additive tolerance for the average objective is multiplied by n in the
oracle inequality for the sum. Apply this comparison to every feasible y. -/
theorem average_error_iff [NeZero n] (y : E) (ε : ℝ) :
    objective f σ g x ≤ objective f σ g y + ε ↔
      (∑ i, f i x) - inner ℝ (σ • g) x ≤
        (∑ i, f i y) - inner ℝ (σ • g) y + (n : ℝ) * ε := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold objective
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne', mul_comm ε]

end LeanOCO.Chapter14.Training

end
