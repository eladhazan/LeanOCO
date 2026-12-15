module

public import LeanOCO.Chapter03.OGD
public import Mathlib.Analysis.Convex.Jensen

/-!
# Weighted averaging for strongly convex losses

Hazan, *Introduction to Online Convex Optimization*, Theorem 2.10.
We reuse the projected update of Chapter 3 with a single objective.
Lean index t denotes the book's iterate t + 1. The output averages the
first T plays, giving the last play T times the weight of the first.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open Finset LeanOCO.Chapter03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {T : ℕ} {x g : ℕ → E} {u : E} {α G : ℝ} {f : E → ℝ}

/-- The step size is 1/α on the first update. -/
noncomputable def averagingRate (α : ℝ) (t : ℕ) : ℝ :=
  2 / (α * ((t : ℝ) + 2))

/-- The normalized weights of Theorem 2.10. -/
noncomputable def averagingWeight (T t : ℕ) : ℝ :=
  2 * ((t : ℝ) + 1) / ((T : ℝ) * (T + 1))

noncomputable def weightedAverage (T : ℕ) (x : ℕ → E) : E :=
  ∑ t ∈ range T, averagingWeight T t • x t

theorem averagingWeight_sum (hT : 0 < T) : ∑ t ∈ range T, averagingWeight T t = 1 := by
  have hsum (n : ℕ) : ∑ t ∈ range n, 2 * ((t : ℝ) + 1) = (n : ℝ) * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  unfold averagingWeight
  rw [← sum_div, hsum, div_self (by positivity)]

theorem weightedAverage_mem (hK : Convex ℝ K) (hT : 0 < T) (hx : ∀ t < T, x t ∈ K) :
    weightedAverage T x ∈ K :=
  hK.sum_mem (fun _ _ => by unfold averagingWeight; positivity) (averagingWeight_sum hT)
    (fun t ht => hx t (mem_range.mp ht))

/-- The coefficient of the squared distance at time t is proportional
to t(t+1). The initial potential is zero even when x₁ is arbitrary. -/
theorem weighted_descent_sum (run : IsOGDRun K T (averagingRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hg : ∀ t < T, ‖g t‖ ≤ G) (hu : u ∈ K)
    (hsub : ∀ t < T, f (x t) + inner ℝ (g t) (u - x t) + α / 2 * ‖u - x t‖ ^ 2 ≤ f u) :
    (∑ t ∈ range T, ((t : ℝ) + 1) * (f (x t) - f u)) +
      α / 4 * T * (T + 1) * ‖x T - u‖ ^ 2 ≤ T * (G ^ 2 / α) := by
  let p := fun t : ℕ => α / 4 * t * (t + 1) * ‖x t - u‖ ^ 2
  have hstep (t : ℕ) (ht : t < T) :
      ((t : ℝ) + 1) * (f (x t) - f u) ≤ p t - p (t + 1) + G ^ 2 / α := by
    have hη : 0 < averagingRate α t := by unfold averagingRate; positivity
    have hw : averagingRate α t * (α * ((t : ℝ) + 2) / 2) = 1 := by
      unfold averagingRate
      field_simp
    have hi := run.two_inner_le hK hu ht (hg t ht) hη hw
    have hs := hsub t ht
    rw [norm_sub_rev, ← neg_sub (x t) u, inner_neg_right] at hs
    have hw' : 0 ≤ (t : ℝ) + 1 := by positivity
    have hcost : ((t : ℝ) + 1) * (averagingRate α t * G ^ 2) ≤ 2 * (G ^ 2 / α) := by
      unfold averagingRate
      field_simp
      linarith only [sq_nonneg G]
    simp only [p, Nat.cast_succ]
    linarith only [hcost, mul_le_mul_of_nonneg_left hi hw', mul_le_mul_of_nonneg_left hs hw']
  have ht := sum_le_sum (s := range T) (fun t ht => hstep t (mem_range.mp ht))
  rw [sum_add_distrib, sum_range_sub', sum_const, card_range, nsmul_eq_mul] at ht
  have h0 : p 0 = 0 := by simp [p]
  rw [h0] at ht
  change _ + p T ≤ _
  linarith only [ht]

/-- Theorem 2.10, specialized to any feasible comparator. No smoothness
or diameter bound is required. -/
theorem weighted_descent_bound (run : IsOGDRun K T (averagingRate α) x g)
    (hf : ConvexOn ℝ K f) (hα : 0 < α) (hT : 0 < T) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hu : u ∈ K)
    (hsub : ∀ t < T, f (x t) + inner ℝ (g t) (u - x t) + α / 2 * ‖u - x t‖ ^ 2 ≤ f u) :
    f (weightedAverage T x) - f u ≤ 2 * G ^ 2 / (α * (T + 1)) := by
  have hj := hf.map_sum_le (p := x) (w := averagingWeight T)
    (fun _ _ => by unfold averagingWeight; positivity) (averagingWeight_sum hT)
    (fun t ht => run.mem t (mem_range.mp ht).le)
  simp only [smul_eq_mul] at hj
  have hs := weighted_descent_sum run hf.1 hα hg hu hsub
  have hs' := (le_add_of_nonneg_right (by positivity)).trans hs
  calc
    _ ≤ ∑ t ∈ range T, averagingWeight T t * (f (x t) - f u) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, averagingWeight_sum hT, one_mul]
      exact sub_le_sub hj le_rfl
    _ = (2 * ∑ t ∈ range T, ((t : ℝ) + 1) * (f (x t) - f u)) / ((T : ℝ) * (T + 1)) := by
      rw [mul_sum, sum_div]
      exact sum_congr rfl fun _ _ => by unfold averagingWeight; ring
    _ ≤ (2 * (T * (G ^ 2 / α))) / ((T : ℝ) * (T + 1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (by norm_num)) (by positivity)
    _ = _ := by field_simp

/-- Algorithm 4 followed by the weighted output in Theorem 2.10. -/
noncomputable def weightedGD [CompleteSpace E] {x₀ : E} (h₀ : x₀ ∈ K) (hcl : IsClosed K)
    (hK : Convex ℝ K) (grad : E → E) (α : ℝ) (T : ℕ) : E :=
  weightedAverage T (ogd (projection ⟨x₀, h₀⟩ hcl hK) x₀ (averagingRate α) (fun _ => grad))

/-- The recursive output is feasible and satisfies the bound for all
comparators simultaneously, including any minimizer. -/
theorem weightedGD_spec [CompleteSpace E] {x₀ : E} (h₀ : x₀ ∈ K) (hcl : IsClosed K)
    (hf : ConvexOn ℝ K f) (hα : 0 < α) (hT : 0 < T) {grad : E → E}
    (hg : ∀ z ∈ K, ‖grad z‖ ≤ G)
    (hsub : ∀ z ∈ K, ∀ w ∈ K, f z + inner ℝ (grad z) (w - z) + α / 2 * ‖w - z‖ ^ 2 ≤ f w) :
    weightedGD h₀ hcl hf.1 grad α T ∈ K ∧
    ∀ u ∈ K, f (weightedGD h₀ hcl hf.1 grad α T) - f u ≤ 2 * G ^ 2 / (α * (T + 1)) := by
  have run := ogd_isRun (projection_spec ⟨x₀, h₀⟩ hcl hf.1) h₀ T (averagingRate α) (fun _ => grad)
  refine ⟨weightedAverage_mem hf.1 hT (fun t ht => run.mem t ht.le), fun u hu => ?_⟩
  exact weighted_descent_bound run hf hα hT (fun t ht => hg _ (run.mem t ht.le)) hu
    (fun t ht => hsub _ (run.mem t ht.le) u hu)

end LeanOCO.Chapter02
