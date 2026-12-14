module

public import LeanOCO.Basic

/-!
# Chapter 7. The conditional gradient recurrence

Lemma 7.2 in Hazan, *Introduction to Online Convex Optimization*, §7.3
(arXiv:1909.05207v3). Here `h t` is the gap after `t` updates, corresponding
to the book's `h_{t+1}`. The first step has weight one, which eliminates
any dependence on the initial gap.
-/

@[expose] public section

namespace LeanOCO.Chapter07

/-- Step size for the update from the book's iterate `t + 1` to `t + 2`. -/
noncomputable def fwWeight (t : ℕ) : ℝ :=
  min 1 (2 / ((t : ℝ) + 1))

@[simp] theorem fwWeight_zero : fwWeight 0 = 1 := by
  have h : (1 : ℝ) ≤ 2 := by norm_num
  simp only [fwWeight, Nat.cast_zero, zero_add, div_one, min_eq_left h]

theorem fwWeight_pos (t : ℕ) : 0 < fwWeight t := by
  unfold fwWeight
  exact lt_min (by norm_num) (by positivity)

theorem fwWeight_le_one (t : ℕ) : fwWeight t ≤ 1 :=
  min_le_left _ _

theorem fwWeight_of_pos {t : ℕ} (ht : 0 < t) :
    fwWeight t = 2 / ((t : ℝ) + 1) := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t from ht)
  apply min_eq_right
  apply (div_le_iff₀ (show 0 < (t : ℝ) + 1 by positivity)).2
  linarith

/-- Lemma 7.2 for any positive number of updates and nonnegative curvature cost. -/
theorem offline_rate {h : ℕ → ℝ} {c : ℝ} {T : ℕ} (hc : 0 ≤ c)
    (hrec : ∀ t < T, h (t + 1) ≤ (1 - fwWeight t) * h t + c * fwWeight t ^ 2)
    (hT : 0 < T) : h T ≤ 4 * c / ((T : ℝ) + 1) := by
  induction T with
  | zero => exact (Nat.lt_irrefl 0 hT).elim
  | succ t ih =>
    rw [Nat.cast_succ]
    have hlast := hrec t (Nat.lt_succ_self t)
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [fwWeight_zero] at hlast
      norm_num at hlast ⊢
      linarith
    · have hprev := ih (fun j hj => hrec j (Nat.lt_succ_of_lt hj)) ht
      calc
        h (t + 1) ≤ (1 - fwWeight t) * h t + c * fwWeight t ^ 2 := hlast
        _ ≤ (1 - fwWeight t) * (4 * c / ((t : ℝ) + 1)) + c * fwWeight t ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr (fwWeight_le_one t))) le_rfl
        _ ≤ 4 * c / ((t : ℝ) + 1 + 1) := by
          rw [fwWeight_of_pos ht]
          field_simp
          linarith only [hc]

/-- With `c = 1`, a nonnegative sequence can satisfy every recurrence and
still start above `4c`. The bound in Lemma 7.2 begins with the second iterate. -/
theorem offline_initial_counterexample :
    ∃ h : ℕ → ℝ, (∀ t, 0 ≤ h t) ∧
      (∀ t, h (t + 1) ≤ (1 - fwWeight t) * h t + 1 * fwWeight t ^ 2) ∧
      4 < h 0 := by
  let h : ℕ → ℝ := fun t => if t = 0 then 5 else 0
  have hnonneg : ∀ t, 0 ≤ h t := by
    intro t
    unfold h
    split <;> norm_num
  refine ⟨h, hnonneg, ?_, by norm_num [h]⟩
  intro t
  have hzero : h (t + 1) = 0 := by simp [h]
  rw [hzero]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (fwWeight_le_one t)) (hnonneg t))
    (by positivity)

end LeanOCO.Chapter07
