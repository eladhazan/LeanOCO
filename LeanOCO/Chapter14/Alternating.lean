module

public import LeanOCO.Basic

/-!
# Unperturbed follow-the-leader can lose every round

Hazan, *Introduction to Online Convex Optimization*, §14.5.
Round zero is the first prediction. Alternating linear losses on [-1,1]
give linear regret even when the offline oracle is exact.
-/

@[expose] public section

noncomputable section

namespace LeanOCO.Chapter14.Alternating

open Finset

def cost (t : ℕ) (u : ℝ) : ℝ := if t % 2 = 0 then u else -u

def total (t : ℕ) (u : ℝ) : ℝ := ∑ i ∈ range t, cost i u

/-- Minimize just the past losses. In case of ties take the largest minimizer. -/
def IsLeader (t : ℕ) (x : ℝ) : Prop :=
  x ∈ Set.Icc (-1 : ℝ) 1 ∧
  (∀ y ∈ Set.Icc (-1 : ℝ) 1, total t x ≤ total t y) ∧
  (∀ y ∈ Set.Icc (-1 : ℝ) 1, total t y = total t x → y ≤ x)

theorem total_eq (t : ℕ) (u : ℝ) : total t u = if t % 2 = 0 then 0 else u := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [show total (t+1) u = total t u + cost t u by simp [total, sum_range_succ], ih]
    by_cases h : t % 2 = 0
    · simp [cost, h, show (t+1) % 2 ≠ 0 by omega]
    · simp [cost, h, show (t+1) % 2 = 0 by omega]

/-- The action is forced by the exact minimization and the stated tie rule. -/
theorem leader_iff (t : ℕ) (x : ℝ) :
    IsLeader t x ↔ x = if t % 2 = 0 then 1 else -1 := by
  by_cases h : t % 2 = 0
  · simp only [IsLeader, total_eq, ite_eq_left h]
    constructor
    · rintro ⟨hx, _, htie⟩
      exact le_antisymm hx.2 (htie 1 (by norm_num) trivial)
    · rintro rfl
      exact ⟨by norm_num, fun _ _ => le_rfl, fun _ hy _ => hy.2⟩
  · simp only [IsLeader, total_eq, ite_eq_right h]
    constructor
    · rintro ⟨hx, hmin, _⟩
      exact le_antisymm (hmin (-1) (by norm_num)) hx.1
    · rintro rfl
      exact ⟨by norm_num, fun _ hy => hy.1, fun _ _ he => he.le⟩

theorem unit_loss {t : ℕ} {x : ℝ} (hx : IsLeader t x) : cost t x = 1 := by
  rw [(leader_iff t x).mp hx]
  by_cases h : t % 2 = 0 <;> simp [cost, h]

/-- The alternating example before Algorithm 42. Every fixed decision costs
zero at even horizons, while any such FTL run incurs standard regret T. -/
theorem ftl_regret {T : ℕ} (hT : Even T) {x : ℕ → ℝ}
    (hx : ∀ t < T, IsLeader t (x t)) :
    (∀ u : ℝ, total T u = 0) ∧
      (∑ t ∈ range T, cost t (x t)) - sInf (total T '' Set.Icc (-1 : ℝ) 1) = T := by
  have hz (u : ℝ) : total T u = 0 := by rw [total_eq, ite_eq_left (Nat.even_iff.mp hT)]
  have hm : IsLeast (total T '' Set.Icc (-1 : ℝ) 1) 0 := by
    refine ⟨⟨0, by norm_num, hz 0⟩, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact (hz u).ge
  have hsum : (∑ t ∈ range T, cost t (x t)) = ∑ _t ∈ range T, (1 : ℝ) :=
    sum_congr rfl fun t ht => unit_loss (hx t (mem_range.mp ht))
  exact ⟨hz, by simp [hsum, hm.csInf_eq]⟩

/-- In particular an exact FTL run exists, with the large regret above. -/
theorem exact_example {T : ℕ} (hT : Even T) :
    ∃ x : ℕ → ℝ, (∀ t, IsLeader t (x t)) ∧
      (∑ t ∈ range T, cost t (x t)) - sInf (total T '' Set.Icc (-1 : ℝ) 1) = T := by
  let x (t : ℕ) : ℝ := if t % 2 = 0 then 1 else -1
  have hx (t) : IsLeader t (x t) := (leader_iff t _).mpr rfl
  exact ⟨x, hx, (ftl_regret hT (x := x) (fun t _ => hx t)).2⟩

end LeanOCO.Chapter14.Alternating
