module

public import LeanOCO.Chapter05.FPLSharp

/-!
# Approximate mean decisions in Algorithm 16

The learner evaluates subgradients at its actual feasible decisions. At
each round the reference mean uses these same past subgradients. No
independence or unbiasedness is needed for the approximation errors.
-/

@[expose] public section

namespace LeanOCO.Chapter05.FPL

open MeasureTheory Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {μ : Measure E} [μ.IsAddRightInvariant] {p q r : E → ℝ} {D σ L η G : ℝ}
  {K : Set E} {m : E → E} {g x : ℕ → E} {u : E} {T : ℕ}

/-- A primal error of ε t adds at most G times ε t to the linear regret.
Here r and q are the primal and dual norms, and G bounds the dual lengths
of the subgradients. The stability term uses the sharp version of 5.8. -/
theorem Oracle.approx_mean_regret (hm : Oracle K m) (h : StableDensity μ p q σ L)
    (geo : Geometry K q D) (hη : 0 < η) (hu : u ∈ K)
    (hr : ∀ v, 0 ≤ r v) (pair : ∀ v w, inner ℝ v w ≤ q v * r w)
    (hg : ∀ t < T, q (g t) ≤ G) {ε : ℕ → ℝ}
    (herr : ∀ t < T, r (x t - mean μ p m g η t) ≤ ε t)
    {f : ℕ → E → ℝ} (hsub : ∀ t < T, x t ∈ K ∧
      f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      η * L * D * (∑ t ∈ range T, q (g t) ^ 2) / 4 + σ * D / η +
        G * ∑ t ∈ range T, ε t := by
  calc
    _ ≤ ∑ t ∈ range T, (inner ℝ (g t) (mean μ p m g η t - u) + G * ε t) := by
      refine sum_le_sum fun t ht => ?_
      have ht' := mem_range.mp ht
      have hs := (hsub t ht').2
      have hb : inner ℝ (g t) (x t - mean μ p m g η t) ≤ G * ε t :=
        (pair _ _).trans (mul_le_mul (hg t ht') (herr t ht') (hr _)
          ((geo.dual_nonneg _).trans (hg t ht')))
      simp only [inner_sub_right] at hs hb ⊢
      linarith only [hs, hb]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (hm.linear_bound h geo hη g T hu) le_rfl

/-- Precision 1/T per round costs at most one unit of total error. -/
theorem sum_approx_error {ε : ℕ → ℝ} (herr : ∀ t < T, ε t ≤ 1 / (T : ℝ)) :
    ∑ t ∈ range T, ε t ≤ 1 := by
  calc
    _ ≤ ∑ _t ∈ range T, (1 / (T : ℝ)) := sum_le_sum fun t ht => herr t (mem_range.mp ht)
    _ ≤ 1 := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact div_self_le_one _

end LeanOCO.Chapter05.FPL
