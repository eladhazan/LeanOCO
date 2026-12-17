module

public import LeanOCO.Chapter14.Local
public import LeanOCO.Chapter03.LowerBound
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Local regret requires smoothing

Chapter 14, Exercise 2. Pair each sign sequence with the sequence that flips
the current sign. The action is unchanged and the two projected gradients
are exactly 2/w apart. Averaging yields a single fixed sequence against
a learner with an independent random seed.
-/

@[expose] public section

noncomputable section

namespace LeanOCO.Chapter14.LowerBound

open Finset TimeSmoothed Chapter09 Chapter03 MeasureTheory

variable {w T : ℕ}

/-- Fin T is zero-based. The window routines index losses from one. -/
def sign (s : Fin T → Bool) (i : ℕ) : ℝ :=
  if h : i - 1 < T then coin (s ⟨i - 1, h⟩) else 1

theorem abs_sign (s : Fin T → Bool) (i : ℕ) : |sign s i| = 1 := by
  unfold sign
  split
  · unfold coin
    split <;> norm_num
  · norm_num

/-- The quadratic costs of the exercise, with step size one. -/
def game (hw : 0 < w) (hwT : w ≤ T) (s : Fin T → Bool) : TimeSmoothed ℝ where
  K := Set.Icc (-1) 1
  ne := ⟨0, by norm_num⟩
  closed := isClosed_Icc
  convex := convex_Icc _ _
  f i x := (x - sign s i) ^ 2 / 2
  g i x := x - sign s i
  T := T
  w := w
  hw := hw
  hwT := hwT
  η := 1
  δ := 1
  hη := by norm_num
  hδ := by norm_num

variable (hw : 0 < w) (hwT : w ≤ T) (s : Fin T → Bool)

theorem gradient (i : ℕ) (x : ℝ) :
    HasGradientAt ((game hw hwT s).f i) ((game hw hwT s).g i x) x := by
  apply HasDerivAt.hasGradientAt'
  change HasDerivAt (fun y => (y - sign s i) ^ 2 / 2) (x - sign s i) x
  convert (((hasDerivAt_id' x).sub_const (sign s i)).pow 2).div_const 2 using 1
  ring

theorem convex (i : ℕ) : ConvexOn ℝ Set.univ ((game hw hwT s).f i) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [game, smul_eq_mul]
  rw [show b = 1 - a by linarith only [hab]]
  have : 0 ≤ a * (1 - a) * (x - y)^2 := by
    have : 0 ≤ 1 - a := by linarith only [hab, hb]
    positivity
  linarith only [this]

/-- The hypotheses of Theorem 14.6 hold with β = 1 and M = G = 2. -/
theorem bounds : (game hw hwT s).Bounds 1 2 2 := by
  have hb (i : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |x - sign s i| ≤ 2 := by
    have h := abs_le.mp (abs_sign s i).le
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, h.1, h.2]
  refine ⟨by norm_num, by norm_num [game], by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i _ _ x _ y _
    simp only [game, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    exact le_of_eq (by ring)
  · intro i _ _ x hx
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hb i x hx) 2
    rw [sq_abs] at hh
    simp only [game, abs_of_nonneg (by positivity : 0 ≤ (x - sign s i) ^ 2 / 2)]
    linarith only [hh]
  · intro i _ _ x hx
    rw [Real.norm_eq_abs]
    exact hb i x hx

/-- The unprojected update stays in the interval, including when zero padding
is active. Each of the w contributions moves toward either a sign or x itself. -/
theorem residual_eq (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (game hw hwT s).residual t x = (game hw hwT s).grad t x := by
  let u := fun i => pad (fun k => x - sign s k) (t - i)
  have hb (i : ℕ) : x - 1 ≤ u i ∧ u i ≤ x + 1 := by
    have h := abs_le.mp (abs_sign s (t-i)).le
    unfold u pad
    split <;> constructor <;> linarith only [hx.1, hx.2, h.1, h.2]
  have hl := sum_le_sum (s := range w) fun i _ => (hb i).1
  have hu := sum_le_sum (s := range w) fun i _ => (hb i).2
  rw [sum_const, card_range, nsmul_eq_mul] at hl hu
  have wh : 0 < (w : ℝ) := by exact_mod_cast hw
  let y := x - (game hw hwT s).grad t x
  have hy : y ∈ (game hw hwT s).K := by
    change x - (w : ℝ)⁻¹ • (∑ i ∈ range w, u i) ∈ Set.Icc (-1 : ℝ) 1
    rw [smul_eq_mul, ← div_eq_inv_mul, Set.mem_Icc]
    constructor
    · rw [le_sub_comm, div_le_iff₀ wh]
      linarith only [hu]
    · rw [sub_le_comm, le_div_iff₀ wh]
      linarith only [hl]
  have hp : Chapter02.IsProjection (game hw hwT s).K y y := ⟨hy, fun _ _ => by simp⟩
  have he := (Chapter02.projection_spec (game hw hwT s).ne (game hw hwT s).closed
    (game hw hwT s).convex y).unique hp (game hw hwT s).convex
  unfold TimeSmoothed.residual pg
  rw [show (game hw hwT s).η = 1 from rfl, inv_one, one_smul, one_smul, he]
  exact sub_sub_cancel _ _

/-- At round t+1 the player receives t and only the first t signs.
All unobserved entries have a fixed placeholder. -/
abbrev Player (T : ℕ) := ℕ → (Fin T → Bool) → ↥(Set.Icc (-1 : ℝ) 1)

def action (A : Player T) (s : Fin T → Bool) (t : ℕ) : ℝ :=
  A t (fun i => if i.val < t then s i else false)

private def flipAt (t : ℕ) (s : Fin T → Bool) (i : Fin T) : Bool :=
  if i.val = t then !(s i) else s i

private theorem action_flip (A : Player T) (t : ℕ) :
    action A (flipAt t s) t = action A s t := by
  have eq : (fun i : Fin T => if i.val < t then flipAt t s i else false) =
      (fun i : Fin T => if i.val < t then s i else false) := by
    funext i
    by_cases hi : i.val < t
    · simp [flipAt, hi, hi.ne]
    · simp [hi]
  unfold action
  rw [eq]

private theorem sign_flip (t : ℕ) (ht : t < T) :
    sign (flipAt t s) (t+1) = -sign s (t+1) := by
  simp [sign, ht, flipAt, coin]
  split <;> simp_all

private theorem grad_flip {t : ℕ} (ht : t < T) (x : ℝ) :
    (game hw hwT (flipAt t s)).grad (t+1) x - (game hw hwT s).grad (t+1) x =
      (w : ℝ)⁻¹ * (2 * sign s (t+1)) := by
  let u := fun (r : Fin T → Bool) (i : ℕ) => pad (fun j => x - sign r j) (t+1-i)
  have old (i : ℕ) (hi : i ≠ 0) : u (flipAt t s) i = u s i := by
    unfold u pad
    split
    · rfl
    · have hn : t + 1 - i - 1 ≠ t := by omega
      simp [sign, flipAt, hn]
  simp only [grad, game, window, smul_eq_mul, ← mul_sub, ← sum_sub_distrib]
  congr 1
  change (∑ i ∈ range w, (u (flipAt t s) i - u s i)) = _
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hw)
    (fun i _ hi => sub_eq_zero.mpr (old i hi))]
  simp only [u, Nat.sub_zero, pad, Nat.succ_ne_zero, ite_false, sign_flip s t ht]
  ring

/-- Conditional on past signs, the two possible values differ by 2/w up
to sign. Their mean square is at least 1/w², even if the past is adversarial. -/
private theorem pair (A : Player T) {t : ℕ} (ht : t < T) :
    2 / (w : ℝ)^2 ≤
      ‖(game hw hwT s).residual (t+1) (action A s t)‖ ^ 2 +
      ‖(game hw hwT (flipAt t s)).residual (t+1) (action A (flipAt t s) t)‖ ^ 2 := by
  have hx : action A s t ∈ Set.Icc (-1 : ℝ) 1 := Subtype.property (A t _)
  rw [action_flip, residual_eq hw hwT _ _ hx, residual_eq hw hwT _ _ hx,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  let a := (game hw hwT s).grad (t+1) (action A s t)
  let b := (game hw hwT (flipAt t s)).grad (t+1) (action A s t)
  have hd : (b-a)^2 = 4 / (w : ℝ)^2 := by
    rw [show b - a = _ from grad_flip hw hwT s ht (action A s t), mul_pow, mul_pow,
      ← sq_abs (sign s (t+1)), abs_sign]
    ring
  change _ ≤ a ^ 2 + b ^ 2
  rw [div_eq_mul_inv] at hd ⊢
  linarith only [hd, sq_nonneg (a+b)]

/-- Averaging the paired inequalities gives the lower bound against any
deterministic causal player, under independent fair signs. -/
theorem expected (A : Player T) :
    (T : ℝ) / (w : ℝ) ^ 2 ≤
      (uniform (Fin T → Bool)).avg (fun r => (game hw hwT r).localRegret (action A r)) := by
  let Q := uniform (Fin T → Bool)
  let e := fun (t : ℕ) (r : Fin T → Bool) =>
    ‖(game hw hwT r).residual (t+1) (action A r t)‖ ^ 2
  have he (t : ℕ) (ht : t ∈ range T) : 1 / (w : ℝ)^2 ≤ Q.avg (e t) := by
    have hi : Function.Involutive (flipAt (T := T) t) := by
      intro r
      funext i
      by_cases h : i.val = t <;> simp [flipAt, h]
    have eq : Q.avg (fun r => e t (flipAt t r)) = Q.avg (e t) :=
      Equiv.sum_comp hi.toPerm (fun r => Q.mass r * e t r)
    have h := Q.avg_mono (f := fun _ => 2 / (w : ℝ)^2)
      (g := fun r => e t r + e t (flipAt t r))
      (fun r => pair hw hwT r A (mem_range.mp ht))
    rw [Law.avg_const, Law.avg_add, eq, div_eq_mul_inv] at h
    rw [div_eq_mul_inv]
    linarith only [h]
  have hs := sum_le_sum he
  rw [sum_const, card_range, nsmul_eq_mul, ← Law.avg_sum Q (range T) e] at hs
  rw [show (T : ℝ) / (w : ℝ)^2 = T * (1 / (w : ℝ)^2) by ring]
  exact hs

/-- Exercise 2. A single fixed quadratic cost sequence works in expectation
over any independent seed distribution. Only the final regret for each
fixed sequence needs to be integrable. -/
theorem fixed_sequence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Ω → Player T)
    (hi : ∀ r, Integrable (fun ω => (game hw hwT r).localRegret (action (A ω) r)) μ) :
    ∃ r, (T : ℝ) / (w : ℝ)^2 ≤
      ∫ ω, (game hw hwT r).localRegret (action (A ω) r) ∂μ := by
  let Q := uniform (Fin T → Bool)
  let R := fun (r : Fin T → Bool) (ω : Ω) => (game hw hwT r).localRegret (action (A ω) r)
  have ha (r : Fin T → Bool) (_ : r ∈ univ) :
      Integrable (fun ω => Q.mass r * R r ω) μ := (hi r).const_mul _
  have h : (T : ℝ) / (w : ℝ)^2 ≤ Q.avg (fun r => ∫ ω, R r ω ∂μ) := by
    have hle := integral_mono (integrable_const ((T : ℝ) / (w : ℝ)^2))
      (integrable_finsetSum _ ha) (fun ω => expected hw hwT (A ω))
    rw [integral_const, probReal_univ, one_smul, integral_finsetSum _ ha] at hle
    simp_rw [integral_const_mul] at hle
    exact hle
  obtain ⟨r, _, hr⟩ := exists_max_image univ (fun r => ∫ ω, R r ω ∂μ) univ_nonempty
  have hmax := Q.avg_mono (f := fun s => ∫ ω, R s ω ∂μ)
    (g := fun _ => ∫ ω, R r ω ∂μ) (fun s => hr s (mem_univ _))
  rw [Law.avg_const] at hmax
  exact ⟨r, h.trans hmax⟩

/-- The exercise for arbitrary measurable causal learners. Measurability
in the random seed suffices because every individual contribution is a
bounded continuous function of the feasible action. -/
theorem fixed_sequence_of_measurable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Ω → Player T)
    (hm : ∀ t r, Measurable (fun ω => (A ω t r : ℝ))) :
    ∃ r, (T : ℝ) / (w : ℝ)^2 ≤
      ∫ ω, (game hw hwT r).localRegret (action (A ω) r) ∂μ := by
  apply fixed_sequence hw hwT A
  intro r
  unfold localRegret
  apply integrable_finsetSum
  intro t _
  let F := fun x => ‖(game hw hwT r).grad (t+1) x‖ ^ 2
  have hc : Continuous F := by
    unfold F grad window
    apply Continuous.pow
    apply Continuous.norm
    simp only [smul_eq_mul]
    apply Continuous.mul continuous_const
    apply continuous_finsetSum
    intro i _
    unfold pad
    split
    · exact continuous_const
    · exact continuous_id.sub continuous_const
  have he (ω : Ω) :
      ‖(game hw hwT r).residual (t+1) (action (A ω) r t)‖ ^ 2 = F (action (A ω) r t) := by
    rw [residual_eq hw hwT _ _ (show action (A ω) r t ∈ Set.Icc (-1 : ℝ) 1 from
      Subtype.property (A ω t _))]
  simp_rw [he]
  have hh : Measurable (fun ω => F (action (A ω) r t)) :=
    hc.measurable.comp (hm t (fun i => if i.val < t then r i else false))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hc).isBounded.exists_norm_le
  exact Integrable.of_bound hh.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => hC _ ⟨action (A ω) r t, Subtype.property (A ω t _), rfl⟩)

end LeanOCO.Chapter14.LowerBound

end
