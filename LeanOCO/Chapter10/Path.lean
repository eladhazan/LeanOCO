module

public import LeanOCO.Chapter10.Mixture
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# From interval regret to dynamic regret

Section 10.2. Use the same one-based rounds as AdaptiveLE. Each block
pays one interval guarantee and at most Gm times its internal movement.
The last block may be shorter than m.
-/

@[expose] public section

namespace LeanOCO.Chapter10

open Finset

variable {E : Type*} [NormedAddCommGroup E] {K : Set E}
variable {x u : ℕ → E} {f : ℕ → E → ℝ} {T m : ℕ} {G A : ℝ}

private theorem within_block (u : ℕ → E) {r t : ℕ} (hrt : r ≤ t) :
    ‖u r - u t‖ ≤ ∑ i ∈ Ico r t, ‖u (i+1) - u i‖ := by
  induction t, hrt using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    rw [sum_Ico_succ_top h]
    calc
      _ ≤ ‖u r - u t‖ + ‖u t - u (t+1)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (u r) (u t) (u (t+1))
      _ ≤ _ := add_le_add ih (norm_sub_rev _ _).le

private theorem AdaptiveLE.block (h : AdaptiveLE K f x T A)
    (hG : 0 ≤ G) (hf : ∀ t, 1 ≤ t → t ≤ T → ∀ a ∈ K, ∀ b ∈ K,
      f t a - f t b ≤ G * ‖a - b‖)
    (hu : ∀ t, 1 ≤ t → t ≤ T → u t ∈ K)
    {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hs : s ≤ T) (hlen : s + 1 - r ≤ m) :
    ∑ t ∈ Ico r (s+1), (f t (x t) - f t (u t)) ≤
      A + G * m * (∑ i ∈ Ico r s, ‖u (i+1) - u i‖) := by
  let V := ∑ i ∈ Ico r s, ‖u (i+1) - u i‖
  have hV : 0 ≤ V := sum_nonneg fun _ _ => norm_nonneg _
  have hur := hu r hr (hrs.trans hs)
  have step (t : ℕ) (ht : t ∈ Ico r (s+1)) :
      f t (x t) - f t (u t) ≤ (f t (x t) - f t (u r)) + G * V := by
    obtain ⟨hrt,hts⟩ := mem_Ico.mp ht
    have htT : t ≤ T := by omega
    have hsub : Ico r t ⊆ Ico r s := by
      intro i hi
      simp only [mem_Ico] at hi ⊢
      omega
    have hd : ‖u r - u t‖ ≤ V :=
      (within_block u hrt).trans (sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => norm_nonneg _))
    have hl := (hf t (hr.trans hrt) htT (u r) hur (u t) (hu t (hr.trans hrt) htT)).trans
      (mul_le_mul_of_nonneg_left hd hG)
    linarith only [hl]
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
  refine add_le_add (h r s hr hrs hs (u r) hur) ?_
  calc
    _ ≤ (m : ℝ) * (G * V) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (mul_nonneg hG hV)
    _ = G * m * V := by ring

/-- Any nonnegative bound on adaptive regret gives a dynamic regret
bound for each positive integer block size m. The path length P in the
book includes 1, so the final sum on the right is P − 1. -/
theorem AdaptiveLE.path_bound (h : AdaptiveLE K f x T A) (hA : 0 ≤ A)
    (hm : 0 < m) (hT : 0 < T) (hG : 0 ≤ G)
    (hf : ∀ t, 1 ≤ t → t ≤ T → ∀ a ∈ K, ∀ b ∈ K,
      f t a - f t b ≤ G * ‖a - b‖)
    (hu : ∀ t, 1 ≤ t → t ≤ T → u t ∈ K) :
    ∑ t ∈ Ico 1 (T+1), (f t (x t) - f t (u t)) ≤
      (⌈(T : ℝ) / m⌉₊ : ℝ) * A + G * m * (∑ t ∈ Ico 1 T, ‖u (t+1) - u t‖) := by
  let R := fun t => f t (x t) - f t (u t)
  let V := fun t => ‖u (t+1) - u t‖
  have blocks (k n : ℕ) (hn : 1 ≤ n) (horizon : n ≤ T) (cap : n ≤ k * m) :
      ∑ t ∈ Ico 1 (n+1), R t ≤ (k : ℝ) * A + G * m * (∑ i ∈ Ico 1 n, V i) := by
    induction k generalizing n with
    | zero => simp only [zero_mul] at cap; omega
    | succ k ih =>
      by_cases small : n ≤ m
      · refine (h.block hG hf hu (r := 1) le_rfl hn horizon
          (show n+1-1 ≤ m by omega)).trans ?_
        exact add_le_add (le_mul_of_one_le_left hA (by exact_mod_cast Nat.succ_pos k)) le_rfl
      let b := n - m
      have hb : 1 ≤ b := by unfold b; omega
      have hbn : b+1 ≤ n := by unfold b; omega
      have hcap : b ≤ k*m := by rw [Nat.succ_mul] at cap; unfold b; omega
      have left := ih b hb (by omega) hcap
      have right := h.block hG hf hu (r := b+1) (by omega) hbn horizon
        (show n + 1 - (b+1) ≤ m by unfold b; omega)
      have sub : Ico (b+1) n ⊆ Ico b n := by
        intro i hi
        simp only [mem_Ico] at hi ⊢
        omega
      have grow : (∑ i ∈ Ico (b+1) n, V i) ≤ ∑ i ∈ Ico b n, V i :=
        sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => norm_nonneg _)
      have endBlock : ∑ t ∈ Ico (b+1) (n+1), R t ≤ A + G * m * (∑ i ∈ Ico b n, V i) :=
        right.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left grow (by positivity)))
      rw [← sum_Ico_consecutive R (show 1 ≤ b+1 by omega) (show b+1 ≤ n+1 by omega),
        ← sum_Ico_consecutive V hb (show b ≤ n by omega), Nat.cast_succ]
      linarith only [left, endBlock]
  apply blocks _ T hT le_rfl
  have ceil := (div_le_iff₀ (show (0 : ℝ) < m by exact_mod_cast hm)).mp
    (Nat.le_ceil ((T : ℝ) / m))
  exact_mod_cast ceil

/-- Quantitative form of the sublinear example after the bound.
Set L = log T. If P L / T tends to zero, the hypothesis holds eventually
for every ε in (0,1]. Hence the normalized upper bound tends to zero. -/
theorem block_rate {L P C ε : ℝ} (hT : 0 < T) (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hG : 0 ≤ G) (hC : 0 ≤ C) (hA : A ≤ C * L) (he : 0 < ε) (he' : ε ≤ 1)
    (hsmall : P * L ≤ ε ^ 2 * T) :
    let b := ⌈Real.sqrt (T * L / P)⌉₊
    (⌈(T : ℝ) / b⌉₊ : ℝ) * A + G * b * (P - 1) ≤ 2 * (C + G) * ε * T := by
  let a := Real.sqrt (T * L / P)
  let b := ⌈a⌉₊
  let k := ⌈(T : ℝ) / b⌉₊
  have hp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0 < a := by unfold a; positivity
  have hab : a ≤ (b : ℝ) := Nat.le_ceil a
  have hb := ha.trans_le hab
  have small : P * L ≤ ε * T := hsmall.trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [he, he']) (Nat.cast_nonneg T))
  have left : L ≤ ε * T := (le_mul_of_one_le_left hl.le hP).trans small
  have right : P ≤ ε * T := (le_mul_of_one_le_right hp.le hL).trans small
  have sq : a^2 * P = T * L := by
    unfold a
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hp.ne']
  have haP : a * P ≤ ε * T := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = (P * L) * T := by rw [mul_pow]; nlinarith only [congrArg (fun z => z*P) sq]
      _ ≤ (ε^2 * T) * T := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg T)
      _ = _ := by ring
  have haL : L ≤ ε * a := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < T by exact_mod_cast hT)).mp
    calc
      _ = a * (a * P) := by rw [← sq]; ring
      _ ≤ a * (ε * T) := mul_le_mul_of_nonneg_left haP ha.le
      _ = _ := by ring
  have kL : (k : ℝ) * L ≤ 2 * ε * T := by
    have hdiv : L / (b : ℝ) ≤ ε :=
      (div_le_iff₀ hb).mpr (haL.trans (mul_le_mul_of_nonneg_left hab he.le))
    calc
      _ ≤ ((T : ℝ) / b + 1) * L :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hl.le
      _ = T * (L / (b : ℝ)) + L := by ring
      _ ≤ 2 * ε * T := by linarith only [left, mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg T)]
  have bP : (b : ℝ) * (P - 1) ≤ 2 * ε * T := by
    have hba : (b : ℝ) ≤ a + 1 := (Nat.ceil_lt_add_one ha.le).le
    calc
      _ ≤ (a+1)*P := mul_le_mul hba (by linarith) (sub_nonneg.mpr hP) (by positivity)
      _ ≤ _ := by linarith only [haP, right]
  change (k : ℝ) * A + G * b * (P - 1) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left kL hC, mul_le_mul_of_nonneg_left bP hG]

end LeanOCO.Chapter10
