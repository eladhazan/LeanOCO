module

public import LeanOCO.Chapter14.Descent
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Local regret and time-smoothed online gradient descent

Chapter 14, §§14.3–14.4. Losses are indexed from 1, with index 0 used for
zero padding. The prediction at round t + 1 is `play a t`. The update after
the last loss is included in the count of projected gradient steps.
-/

@[expose] public section

namespace LeanOCO.Chapter14

open Finset Chapter09
noncomputable section

/-- Input to Algorithm 41. The vector `g t x` is used as the gradient of
`f t` at `x`, as in the upper quadratic model of Chapter 2. -/
structure TimeSmoothed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  K : Set E
  ne : K.Nonempty
  closed : IsClosed K
  convex : Convex ℝ K
  f : ℕ → E → ℝ
  g : ℕ → E → E
  T : ℕ
  w : ℕ
  hw : 0 < w
  hwT : w ≤ T
  η : ℝ
  δ : ℝ
  hη : 0 < η
  hδ : 0 < δ

namespace TimeSmoothed

section Window

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Index zero stands for all nonpositive indices. -/
def pad (u : ℕ → V) (t : ℕ) : V := if t = 0 then 0 else u t

/-- The zero-padded window average, including the current round. -/
def window (u : ℕ → V) (w t : ℕ) : V :=
  (w : ℝ)⁻¹ • ∑ i ∈ range w, pad u (t - i)

theorem window_zero (u : ℕ → V) (w : ℕ) : window u w 0 = 0 := by
  simp [window, pad]

/-- The change of window keeps w fixed, including at w = 1. -/
theorem window_change (u : ℕ → V) (w t : ℕ) :
    window u w (t + 1) - window u w t =
      (w : ℝ)⁻¹ • (u (t + 1) - pad u (t + 1 - w)) := by
  have h := sum_range_succ' (fun i => pad u (t + 1 - i)) w
  rw [sum_range_succ] at h
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
    show pad u (t + 1) = u (t + 1) by simp [pad]] at h
  unfold window
  rw [← smul_sub]
  congr 1
  rw [sub_eq_sub_iff_add_eq_add, h, add_comm]

omit [NormedSpace ℝ V] in
private theorem pad_norm_le {u : ℕ → V} {T t : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ i, 0 < i → i ≤ T → ‖u i‖ ≤ B) (ht : t ≤ T) :
    ‖pad u t‖ ≤ B := by
  by_cases h : t = 0
  · simpa [pad, h] using hB
  · simpa [pad, h] using hu t (Nat.pos_of_ne_zero h) ht

theorem window_norm_le {u : ℕ → V} {w T t : ℕ} {B : ℝ}
    (hw : 0 < w) (hB : 0 ≤ B) (hu : ∀ i, 0 < i → i ≤ T → ‖u i‖ ≤ B)
    (ht : t ≤ T) : ‖window u w t‖ ≤ B := by
  have hp : 0 < (w : ℝ) := by exact_mod_cast hw
  rw [window, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ)⁻¹)]
  calc
    _ ≤ (w : ℝ)⁻¹ * (∑ _i ∈ range w, B) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (sum_le_sum fun _i _ => pad_norm_le hB hu (by omega))) (by positivity)
    _ = B := by rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hp.ne']

theorem window_change_le {u : ℕ → V} {T t : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ i, 0 < i → i ≤ T → ‖u i‖ ≤ B) (ht : t < T)
    (w : ℕ) : ‖window u w (t + 1) - window u w t‖ ≤ 2 * B / w := by
  rw [window_change, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ)⁻¹),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hu _ (Nat.succ_pos _) ht)
    (pad_norm_le hB hu (by omega)))

end Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : TimeSmoothed E)

/-- Smoothness and bounds on the individual costs over the finite horizon.
The window properties are proved below from these hypotheses. -/
structure Bounds (β M G : ℝ) : Prop where
  beta : 0 < β
  eta : A.η < 2 / β
  value : 0 ≤ M
  gradient : 0 ≤ G
  smooth : ∀ i, 0 < i → i ≤ A.T → Chapter02.UpperModelOn A.K (A.f i) (A.g i) β
  cost_le : ∀ i, 0 < i → i ≤ A.T → ∀ x ∈ A.K, |A.f i x| ≤ M
  grad_le : ∀ i, 0 < i → i ≤ A.T → ∀ x ∈ A.K, ‖A.g i x‖ ≤ G

/-- F at the end of round t. -/
def loss (t : ℕ) (x : E) : ℝ := window (fun i => A.f i x) A.w t

/-- Average of the gradients in the same window. -/
def grad (t : ℕ) (x : E) : E := window (fun i => A.g i x) A.w t

variable {A} {β M G : ℝ} {t : ℕ} {x : E}

theorem Bounds.loss_le (h : A.Bounds β M G) (ht : t ≤ A.T) (hx : x ∈ A.K) :
    |A.loss t x| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact window_norm_le A.hw h.value (fun i hi hi' => by
    rw [Real.norm_eq_abs]
    exact h.cost_le i hi hi' x hx) ht

theorem Bounds.loss_change_le (h : A.Bounds β M G) (ht : t < A.T) (hx : x ∈ A.K) :
    A.loss (t + 1) x - A.loss t x ≤ 2 * M / A.w := by
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  exact window_change_le h.value (fun i hi hi' => by
    rw [Real.norm_eq_abs]
    exact h.cost_le i hi hi' x hx) ht A.w

/-- The averaged gradients satisfy the same upper model, even in the first
w − 1 rounds when some terms are identically zero. -/
theorem Bounds.window_smooth (h : A.Bounds β M G) (ht : t ≤ A.T) :
    Chapter02.UpperModelOn A.K (A.loss t) (A.grad t) β := by
  intro x hx y hy
  have hs (i : ℕ) :
      pad (fun k => A.f k y) (t-i) ≤ pad (fun k => A.f k x) (t-i) +
        inner ℝ (pad (fun k => A.g k x) (t-i)) (y-x) + β / 2 * ‖y-x‖ ^ 2 := by
    by_cases hi : t - i = 0
    · simp only [pad, hi, ite_true, inner_zero_left, add_zero, zero_add]
      have := h.beta
      positivity
    · simpa only [pad, ite_eq_right hi] using
        h.smooth (t-i) (Nat.pos_of_ne_zero hi) (by omega) x hx y hy
  have ha := sum_le_sum (s := range A.w) fun i _ => hs i
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_inner] at ha
  have hw : 0 < (A.w : ℝ) := by exact_mod_cast A.hw
  unfold loss grad window
  rw [smul_eq_mul, smul_eq_mul, real_inner_smul_left]
  apply le_trans (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (A.w : ℝ)⁻¹))
  rw [mul_add, mul_add, inv_mul_cancel_left₀ hw.ne']

variable [CompleteSpace E]

/-- Projected gradient of the current window average. -/
def residual (A : TimeSmoothed E) (t : ℕ) (x : E) : E :=
  pg A.ne A.closed A.convex A.η x (A.grad t x)

/-- Definition 14.4. At time t + 1, the learner plays x t, then learns
the current cost. The summand uses the new window, including that cost. -/
def localRegret (A : TimeSmoothed E) (x : ℕ → E) : ℝ :=
  ∑ t ∈ range A.T, ‖A.residual (t + 1) (x t)‖ ^ 2

/-- Proposition 14.5. The left-hand side is the expectation under the
uniform law on the finite sample of rounds, conditional on the trajectory. -/
theorem uniform_iterate (A : TimeSmoothed E) (x : ℕ → E) :
    letI : NeZero A.T := ⟨(lt_of_lt_of_le A.hw A.hwT).ne'⟩
    (uniform (Fin A.T)).avg (fun t => ‖A.residual (t.val + 1) (x t.val)‖ ^ 2) =
      A.localRegret x / A.T := by
  simp only [Law.avg, uniform, Fintype.card_fin]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range
    (fun t => ‖A.residual (t+1) (x t)‖ ^ 2), div_eq_inv_mul, localRegret]

/-- Projected descent iterates, before applying the stopping rule. -/
def innerIter (A : TimeSmoothed E) (t : ℕ) (x : E) : ℕ → E
  | 0 => x
  | n + 1 =>
    let y := A.innerIter t x n
    y - A.η • A.residual t y

theorem innerIter_mem (A : TimeSmoothed E) (t : ℕ) (hx : x ∈ A.K) (n : ℕ) :
    A.innerIter t x n ∈ A.K := by
  cases n with
  | zero => exact hx
  | succ n =>
    rw [innerIter]
    exact pg_step_mem A.ne A.closed A.convex A.hη _ _

/-- The guaranteed decrease per active step. -/
def dropPerStep (A : TimeSmoothed E) (β : ℝ) : ℝ :=
  (A.η - β * A.η ^ 2 / 2) * (A.δ / A.w) ^ 2

omit [CompleteSpace E] in
theorem Bounds.coeff_pos (h : A.Bounds β M G) : 0 < A.η - β * A.η ^ 2 / 2 := by
  have e := (lt_div_iff₀ h.beta).mp h.eta
  nlinarith only [mul_lt_mul_of_pos_left e A.hη]

omit [CompleteSpace E] in
theorem Bounds.drop_pos (h : A.Bounds β M G) : 0 < A.dropPerStep β := by
  exact mul_pos h.coeff_pos (pow_pos (div_pos A.hδ (by exact_mod_cast A.hw)) 2)

theorem Bounds.decrease (h : A.Bounds β M G) (ht : t ≤ A.T) (hx : x ∈ A.K)
    (hr : A.δ / A.w < ‖A.residual t x‖) :
    A.loss t (x - A.η • A.residual t x) - A.loss t x ≤ -A.dropPerStep β := by
  have hs := pg_descent A.ne A.closed A.convex A.hη hx (h.window_smooth ht x hx)
  apply hs.trans
  unfold dropPerStep
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg A.hδ.le (by positivity)) hr.le 2) h.coeff_pos.le

private theorem progress_until (h : A.Bounds β M G) (ht : t ≤ A.T) (hx : x ∈ A.K)
    (n : ℕ) (hr : ∀ j < n, A.δ / A.w < ‖A.residual t (A.innerIter t x j)‖) :
    A.loss t (A.innerIter t x n) - A.loss t x ≤ -(n : ℝ) * A.dropPerStep β := by
  induction n with
  | zero => simp [innerIter]
  | succ n ih =>
    have hk := ih fun j hj => hr j (by omega)
    have hd := h.decrease ht (A.innerIter_mem t hx n) (hr n (by omega))
    rw [innerIter, Nat.cast_succ]
    linarith only [hk, hd]


/-- Lemma 14.8, termination. If the test never failed, a bounded loss
would decrease by an arbitrarily large amount. -/
theorem termination (h : A.Bounds β M G) (ht : t ≤ A.T) (hx : x ∈ A.K) :
    ∃ n, ‖A.residual t (A.innerIter t x n)‖ ≤ A.δ / A.w := by
  by_contra hn
  obtain ⟨n,hn'⟩ := exists_nat_gt (2 * M / A.dropPerStep β)
  have big := (div_lt_iff₀ h.drop_pos).mp hn'
  have hd := progress_until h ht hx n fun j _ =>
    lt_of_not_ge fun hj => hn ⟨j, hj⟩
  linarith only [big, hd, (abs_le.mp (h.loss_le ht hx)).2,
    (abs_le.mp (h.loss_le ht (A.innerIter_mem t hx n))).1]

open scoped Classical

/-- First index at which the stopping test succeeds. The default is only
for data outside the assumptions, by `termination`. -/
def count (A : TimeSmoothed E) (t : ℕ) (x : E) : ℕ :=
  if h : ∃ n, ‖A.residual t (A.innerIter t x n)‖ ≤ A.δ / A.w then Nat.find h else 0

/-- One full inner loop, possibly with zero steps. -/
def epoch (A : TimeSmoothed E) (t : ℕ) (x : E) : E :=
  A.innerIter t x (A.count t x)

/-- Exactly the first count steps are taken, each with a strict test. -/
theorem count_spec (h : A.Bounds β M G) (ht : t ≤ A.T) (hx : x ∈ A.K) :
    ‖A.residual t (A.epoch t x)‖ ≤ A.δ / A.w ∧
    ∀ j < A.count t x, A.δ / A.w < ‖A.residual t (A.innerIter t x j)‖ := by
  have ex := termination h ht hx
  unfold epoch count
  rw [dite_eq_left ex]
  exact ⟨Nat.find_spec ex, fun j hj => lt_of_not_ge (Nat.find_min ex hj)⟩

/-- Lemma 14.8. Apply the per-step estimate up to the first stopping index. -/
theorem epoch_progress (h : A.Bounds β M G) (ht : t ≤ A.T) (hx : x ∈ A.K) :
    A.loss t (A.epoch t x) - A.loss t x ≤
      -(A.count t x : ℝ) * (A.η - β * A.η ^ 2 / 2) * A.δ ^ 2 / (A.w : ℝ) ^ 2 := by
  refine (progress_until h ht hx _ (count_spec h ht hx).2).trans_eq ?_
  rw [dropPerStep, div_pow]
  ring

/-- Algorithm 41. Start at a, then finish the epoch of round t + 1 before
predicting at the next round. The final update is included. -/
def play (A : TimeSmoothed E) (a : E) : ℕ → E
  | 0 => a
  | t + 1 => A.epoch (t+1) (A.play a t)

/-- Total number of individual projected steps on the window averages. -/
def steps (A : TimeSmoothed E) (a : E) : ℕ :=
  ∑ t ∈ range A.T, A.count (t+1) (A.play a t)

variable {a : E}

theorem play_mem (ha : a ∈ A.K) (t : ℕ) : A.play a t ∈ A.K := by
  induction t with
  | zero => exact ha
  | succ t ih =>
    rw [play, epoch]
    exact A.innerIter_mem _ ih _

theorem stopped (h : A.Bounds β M G) (ha : a ∈ A.K) (ht : t ≤ A.T) :
    ‖A.residual t (A.play a t)‖ ≤ A.δ / A.w := by
  cases t with
  | zero =>
    rw [play, residual, grad, window_zero, pg_zero _ _ _ ha, norm_zero]
    exact div_nonneg A.hδ.le (by positivity)
  | succ t =>
    rw [play]
    exact (count_spec h ht (play_mem ha t)).1

theorem residual_le (h : A.Bounds β M G) (ha : a ∈ A.K) (ht : t < A.T) :
    ‖A.residual (t + 1) (A.play a t)‖ ≤ (A.δ + 2 * G) / A.w := by
  have hx := play_mem ha t
  let u : ℕ → E := fun i => A.g i (A.play a t)
  have hg : ‖A.grad (t+1) (A.play a t) - A.grad t (A.play a t)‖ ≤ 2 * G / A.w :=
    window_change_le (u := u) h.gradient (fun i hi hi' => h.grad_le i hi hi' _ hx) ht A.w
  have he : ‖A.residual (t+1) (A.play a t) - A.residual t (A.play a t)‖ ≤ 2 * G / A.w :=
    (pg_nonexpansive A.ne A.closed A.convex A.hη _ _ _).trans hg
  calc
    _ ≤ ‖A.residual (t+1) (A.play a t) - A.residual t (A.play a t)‖ +
        ‖A.residual t (A.play a t)‖ := norm_le_norm_sub_add _ _
    _ ≤ 2 * G / A.w + A.δ / A.w := add_le_add he (stopped h ha ht.le)
    _ = _ := by rw [← add_div, add_comm]

theorem regret_le (h : A.Bounds β M G) (ha : a ∈ A.K) :
    A.localRegret (A.play a) ≤ (A.δ + 2 * G) ^ 2 * A.T / (A.w : ℝ) ^ 2 := by
  unfold localRegret
  refine (sum_le_sum fun t ht =>
    pow_le_pow_left₀ (norm_nonneg _) (residual_le h ha (mem_range.mp ht)) 2).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, div_pow]
  ring


/-- Charge each epoch to the fresh-minus-expired loss pair and its decrease. -/
theorem step_budget (h : A.Bounds β M G) (ha : a ∈ A.K) :
    (A.steps a : ℝ) * A.dropPerStep β ≤ 2 * M * A.T / A.w + M := by
  let V (t : ℕ) := A.loss t (A.play a t)
  have hstep (t : ℕ) (ht : t ∈ range A.T) :
      V (t+1) - V t ≤ 2 * M / A.w -
        (A.count (t+1) (A.play a t) : ℝ) * A.dropPerStep β := by
    have hlt := mem_range.mp ht
    have hx := play_mem ha t
    have hp := progress_until h (t := t+1) hlt hx _ (count_spec h hlt hx).2
    unfold V
    rw [play, epoch]
    linarith only [h.loss_change_le hlt hx, hp]
  have hs := sum_le_sum hstep
  rw [sum_range_sub, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← sum_mul] at hs
  have h0 : V 0 = 0 := window_zero _ _
  have hl : -M ≤ V A.T := (abs_le.mp (h.loss_le le_rfl (play_mem ha A.T))).1
  unfold steps
  rw [Nat.cast_sum]
  rw [show 2 * M * A.T / A.w = (A.T : ℝ) * (2 * M / A.w) by ring]
  linarith only [hs, h0, hl]

theorem steps_le (h : A.Bounds β M G) (ha : a ∈ A.K) :
    (A.steps a : ℝ) ≤ M * (2 * A.T * A.w + (A.w : ℝ) ^ 2) /
      (A.δ ^ 2 * (A.η - β * A.η ^ 2 / 2)) := by
  have hw : 0 < (A.w : ℝ) := by exact_mod_cast A.hw
  rw [le_div_iff₀ (mul_pos (pow_pos A.hδ 2) h.coeff_pos)]
  have hs := step_budget h ha
  unfold dropPerStep at hs
  field_simp at hs
  linarith only [hs]

/-- Theorem 14.6. Both conclusions for the actual trajectory, from the
individual cost, gradient and smoothness assumptions. -/
theorem regret_and_steps (h : A.Bounds β M G) (ha : a ∈ A.K) :
    A.localRegret (A.play a) ≤ (A.δ + 2 * G) ^ 2 * A.T / (A.w : ℝ) ^ 2 ∧
    (A.steps a : ℝ) ≤ M * (2 * A.T * A.w + (A.w : ℝ) ^ 2) /
      (A.δ ^ 2 * (A.η - β * A.η ^ 2 / 2)) :=
  ⟨regret_le h ha, steps_le h ha⟩

/-- The parameter choice following Theorem 14.6. -/
theorem tuned (h : A.Bounds β M G) (ha : a ∈ A.K)
    (hη : A.η = 1 / β) (hδ : A.δ = G) :
    A.localRegret (A.play a) ≤ 9 * G ^ 2 * A.T / (A.w : ℝ) ^ 2 ∧
    (A.steps a : ℝ) ≤ 6 * M * β * A.T * A.w / G ^ 2 := by
  obtain ⟨hr, hs⟩ := regret_and_steps h ha
  constructor
  · rw [hδ] at hr
    exact hr.trans_eq (by ring)
  · have hG : 0 < G := hδ ▸ A.hδ
    have hβ := h.beta
    have hM := h.value
    have hw : (A.w : ℝ) ≤ A.T := by exact_mod_cast A.hwT
    rw [hδ, hη, show 1 / β - β * (1 / β) ^ 2 / 2 = 1 / (2 * β) by
      field_simp; ring] at hs
    refine hs.trans ?_
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ M * (A.w : ℝ))]

/-- The prediction at round t + 1 uses only gradients of the first t costs
on the feasible set. The objective values themselves are not queried. -/
theorem play_causal (ha : a ∈ A.K) (f : ℕ → E → ℝ) (g : ℕ → E → E)
    (hg : ∀ i, 0 < i → i ≤ t → ∀ y ∈ A.K, A.g i y = g i y) :
    A.play a t = ({ A with f := f, g := g }).play a t := by
  let B := { A with f := f, g := g }
  have hr (s : ℕ) (hs : s ≤ t) (y : E) (hy : y ∈ A.K) : A.residual s y = B.residual s y := by
    apply congrArg (pg A.ne A.closed A.convex A.η y)
    apply congrArg (fun u : E => (A.w : ℝ)⁻¹ • u)
    apply sum_congr rfl
    intro i _
    by_cases hz : s - i = 0
    · simp [pad, hz]
    · simp [pad, hz, B, hg _ (Nat.pos_of_ne_zero hz) (by omega) y hy]
  have he (s : ℕ) (hs : s ≤ t) (z : E) (hz : z ∈ A.K) : A.epoch s z = B.epoch s z := by
    have hi (n : ℕ) : A.innerIter s z n = B.innerIter s z n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [innerIter, innerIter, hr s hs _ (A.innerIter_mem s hz n), ih]
    have hp : (fun n => ‖A.residual s (A.innerIter s z n)‖ ≤ A.δ / A.w) =
        (fun n => ‖B.residual s (B.innerIter s z n)‖ ≤ B.δ / B.w) := by
      funext n
      rw [hr s hs _ (A.innerIter_mem s hz n), hi]
    have hc : A.count s z = B.count s z :=
      congrArg (fun p : ℕ → Prop => if h : ∃ n, p n then Nat.find h else 0) hp
    rw [epoch, epoch, hc, hi]
  suffices ∀ s ≤ t, A.play a s = B.play a s from this _ le_rfl
  intro s
  induction s with
  | zero => exact fun _ => rfl
  | succ s ih =>
    intro hs
    rw [play, play, he _ hs _ (play_mem ha s), ih (by omega)]

namespace Peak

variable {w T : ℕ} {η δ : ℝ}

/-- The repeated cost 1 − x² of §14.5, with arbitrary window size. -/
def game (hw : 0 < w) (hwT : w ≤ T) (hη : 0 < η) (hδ : 0 < δ) : TimeSmoothed ℝ where
  K := Set.Icc (-1) 1
  ne := ⟨0, by norm_num⟩
  closed := isClosed_Icc
  convex := convex_Icc _ _
  f _ x := 1 - x ^ 2
  g _ x := -(2 * x)
  T := T
  w := w
  hw := hw
  hwT := hwT
  η := η
  δ := δ
  hη := hη
  hδ := hδ

variable (hw : 0 < w) (hwT : w ≤ T) (hη : 0 < η) (hδ : 0 < δ)

theorem gradient (i : ℕ) (x : ℝ) :
    HasGradientAt ((game hw hwT hη hδ).f i) ((game hw hwT hη hδ).g i x) x := by
  apply HasDerivAt.hasGradientAt'
  change HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x
  simpa using (((hasDerivAt_id' x).pow 2).const_sub 1)

/-- The example satisfies the Chapter 14 model, with smoothness 2. -/
theorem bounds (he : η < 1) : (game hw hwT hη hδ).Bounds 2 1 2 := by
  refine ⟨by norm_num, by simpa [game] using he, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i _ _ x _ y _
    simp only [game, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    linarith only [sq_nonneg (y - x)]
  · intro i _ _ x hx
    change |1 - x ^ 2| ≤ 1
    have h := (sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr ⟨hx.1, hx.2⟩)
    rw [abs_le]
    constructor <;> linarith only [h, sq_nonneg x]
  · intro i _ _ x hx
    change ‖-(2 * x)‖ ≤ 2
    rw [norm_neg, Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hx.1, hx.2]

/-- Starting at zero, Algorithm 41 never moves. Its local regret is zero,
yet the standard regret, against the best fixed decision, is exactly T. -/
theorem separation :
    let A := game hw hwT hη hδ
    (∀ t, A.play 0 t = 0) ∧ A.localRegret (A.play 0) = 0 ∧
    (∑ t ∈ range T, A.f (t+1) (A.play 0 t)) -
      sInf ((fun u => ∑ t ∈ range T, A.f (t+1) u) '' A.K) = (T : ℝ) := by
  intro A
  have hr (t : ℕ) : A.residual t 0 = 0 := by
    have hg : A.grad t 0 = 0 := by simp [grad, A, game, window, pad]
    rw [residual, hg, pg_zero _ _ _ (by change (0 : ℝ) ∈ Set.Icc (-1) 1; norm_num)]
  have hc (t : ℕ) : A.count t 0 = 0 := by
    have hz : ‖A.residual t (A.innerIter t 0 0)‖ ≤ A.δ / A.w := by
      rw [innerIter, hr, norm_zero]
      exact div_nonneg A.hδ.le (by positivity)
    unfold count
    rw [dite_eq_left (show ∃ n, ‖A.residual t (A.innerIter t 0 n)‖ ≤ A.δ / A.w from ⟨0, hz⟩)]
    exact (Nat.find_eq_zero _).mpr hz
  have hp (t : ℕ) : A.play 0 t = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => rw [play, ih, epoch, hc, innerIter]
  have hl : IsLeast ((fun u => ∑ t ∈ range T, A.f (t+1) u) '' A.K) 0 := by
    constructor
    · exact ⟨1, by norm_num [A, game], by simp [A, game]⟩
    · rintro _ ⟨u, hu, rfl⟩
      apply sum_nonneg
      intro i _
      exact sub_nonneg.mpr ((sq_le_one_iff_abs_le_one u).mpr (abs_le.mpr ⟨hu.1, hu.2⟩))
  refine ⟨hp, ?_, ?_⟩
  · simp [localRegret, hp, hr]
  · rw [hl.csInf_eq]
    simp only [hp]
    simp [A, game]

end Peak

end TimeSmoothed
end
end LeanOCO.Chapter14
