module

public import LeanOCO.Chapter12.Extension
public import Mathlib.Analysis.Convex.Hull

/-!
# The two-expert example, §12.2.2

Every realization of the sampled signs suffers the same loss for the fixed
convex loss |x|. The feedback used by one-call boosting depends on the sign
just drawn, which makes its realized linear regret large as well.
-/

@[expose] public section

namespace LeanOCO.Chapter12.TwoExperts

open Finset LeanOCO.Chapter02

variable {p : ℝ → ℝ} {w : ℕ → ℝ} {T : ℕ}

/-- The equal mixture is feasible and minimizes the cumulative absolute loss. -/
theorem best_mixture (T : ℕ) :
    0 ∈ convexHull ℝ ({-1, 1} : Set ℝ) ∧
    ∀ x : ℝ, (∑ _t ∈ range T, |(0 : ℝ)|) ≤ ∑ _t ∈ range T, |x| := by
  constructor
  · have ha : (-1 : ℝ) ∈ convexHull ℝ ({-1, 1} : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have hb : (1 : ℝ) ∈ convexHull ℝ ({-1, 1} : Set ℝ) :=
      subset_convexHull ℝ _ (by simp)
    have h := convex_convexHull ℝ ({-1, 1} : Set ℝ) ha hb (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    rw [show (1/2 : ℝ) • (-1 : ℝ) + (1/2 : ℝ) • (1 : ℝ) = 0 by norm_num [smul_eq_mul]] at h
    exact h
  · intro x
    exact sum_le_sum fun _ _ => by rw [abs_zero]; exact abs_nonneg _

private theorem sign_mem {x : ℝ} (hx : x = -1 ∨ x = 1) :
    x ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hx with rfl | rfl <;> norm_num [Set.mem_Icc]

/-- With γ = 1, rescaling and projecting leave each sampled sign unchanged. -/
theorem projected_sign (hp : ∀ x, IsProjection (Set.Icc (-1 : ℝ) 1) x (p x))
    {x : ℝ} (hx : x = -1 ∨ x = 1) : p (x / 1) = x := by
  have h := distance_zero hp (sign_mem hx)
  rw [distance, norm_eq_zero, sub_eq_zero] at h
  rw [div_one, ← h]

/-- Each sign supports the penalized absolute loss at itself. The mean
zero also admits the zero subgradient. -/
theorem supporting_slope (hp : ∀ x, IsProjection (Set.Icc (-1 : ℝ) 1) x (p x))
    {x : ℝ} (hx : x = 0 ∨ x = -1 ∨ x = 1) (y : ℝ) :
    penalize p 1 abs x + inner ℝ x (y - x) ≤ penalize p 1 abs y := by
  have hm : x ∈ Set.Icc (-1 : ℝ) 1 := by
    rcases hx with rfl | hs
    · norm_num [Set.mem_Icc]
    · exact sign_mem hs
  have hd : 0 ≤ distance p y := norm_nonneg _
  simp only [penalize, NNReal.coe_one, one_mul, distance_zero hp hm, add_zero, Real.inner_apply]
  rcases hx with rfl | rfl | rfl <;> norm_num <;>
    linarith only [hd, le_abs_self y, neg_le_abs y, abs_nonneg y]

/-- Against the best fixed mixture the gap is exactly T on every sample path. -/
theorem absolute_regret (hp : ∀ x, IsProjection (Set.Icc (-1 : ℝ) 1) x (p x))
    (hw : ∀ t < T, w t = -1 ∨ w t = 1) :
    (∑ t ∈ range T, |p (w t / 1)|) - (∑ _t ∈ range T, |(0 : ℝ)|) = (T : ℝ) := by
  have h (t : ℕ) (ht : t ∈ range T) : |p (w t / 1)| = 1 := by
    have hs := hw t (mem_range.mp ht)
    rw [projected_sign hp hs]
    rcases hs with hs | hs <;> rw [hs] <;> norm_num
  rw [sum_congr rfl h]
  simp

/-- For G = 1 and D = 2, the feedback has slope w/4. -/
noncomputable def feedback (w x : ℝ) : ℝ := w * x / 4

theorem feedback_range {x y z : ℝ} (hx : x = -1 ∨ x = 1)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    feedback x y - feedback x z ≤ 1 := by
  unfold feedback
  rcases hx with rfl | rfl <;> linarith only [hy.1, hy.2, hz.1, hz.2]

/-- Even though each loss has range at most one, the resulting cumulative
loss is T/4 and one of the two experts has nonpositive cumulative loss. -/
theorem linear_regret (hw : ∀ t < T, w t = -1 ∨ w t = 1) :
    (∑ t ∈ range T, feedback (w t) (w t)) = (T : ℝ) / 4 ∧
    min (∑ t ∈ range T, feedback (w t) (-1)) (∑ t ∈ range T, feedback (w t) 1) ≤ 0 := by
  constructor
  · have h (t : ℕ) (ht : t ∈ range T) : feedback (w t) (w t) = 1 / 4 := by
      rcases hw t (mem_range.mp ht) with hs | hs <;> norm_num [feedback, hs]
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
    ring
  · have h : (∑ t ∈ range T, feedback (w t) (-1)) + (∑ t ∈ range T, feedback (w t) 1) = 0 := by
      rw [← sum_add_distrib]
      exact sum_eq_zero fun t _ => by unfold feedback; ring
    rcases le_total (∑ t ∈ range T, feedback (w t) 1) 0 with hs | hs
    · exact (min_le_right _ _).trans hs
    · exact (min_le_left _ _).trans (by linarith only [h, hs])

end LeanOCO.Chapter12.TwoExperts
