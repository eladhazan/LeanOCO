module

public import LeanOCO.Chapter09.Azuma
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Azuma's inequality for general filtrations

Theorem 9.7 with an arbitrary underlying probability measure.
We only use the conditional expectation identity against bounded
predictable exponential factors.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open MeasureTheory Real Filter
open scoped MeasureTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℕ m} {X : ℕ → Ω → ℝ} {T : ℕ}

/-- An exponential bound for the centered terminal value. -/
theorem martingale_mgf (h : MeasureTheory.Martingale X F μ)
    (hd : ∀ t < T, ∀ᵐ ω ∂μ, |X (t+1) ω - X t ω| ≤ 1) (a : ℝ) :
    Integrable (fun ω => exp (a * (X T ω - X 0 ω))) μ ∧
    (∫ ω, exp (a * (X T ω - X 0 ω)) ∂μ) ≤ exp (T * (a^2 / 2)) := by
  induction T with
  | zero => simp
  | succ t ih =>
    obtain ⟨hb,hm⟩ := ih (fun i hi => hd i (by omega))
    let b := fun ω => exp (a * (X t ω - X 0 ω))
    let d := fun ω => X (t+1) ω - X t ω
    have hbm : StronglyMeasurable[F t] b :=
      continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_const.mul ((h.stronglyMeasurable t).sub
          ((h.stronglyMeasurable 0).mono (F.mono (Nat.zero_le t)))))
    have hi : Integrable d μ := (h.integrable (t+1)).sub (h.integrable t)
    have hprod : Integrable (b * d) μ := hb.mul_bdd hi.1 (by
      simp only [Real.norm_eq_abs]
      exact hd t (by omega))
    have hz : (∫ ω, (b * d) ω ∂μ) = 0 := by
      have hd0 : μ[d | F t] =ᵐ[μ] 0 := by
        refine (condExp_sub (h.integrable (t+1)) (h.integrable t) (F t)).trans ?_
        filter_upwards [h.condExp_ae_eq (Nat.le_succ t), h.condExp_ae_eq (le_refl t)]
          with ω h₁ h₂
        simp [h₁,h₂]
      rw [← integral_condExp (F.le t)]
      refine Eq.trans (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left
        hbm hprod hi)) ?_
      refine Eq.trans (integral_congr_ae (Filter.EventuallyEq.mul
        (Filter.EventuallyEq.rfl : b =ᵐ[μ] b) hd0)) (by simp)
    let C := (exp a - exp (-a))/2
    have he : ∀ᵐ ω ∂μ, exp (a * (X (t+1) ω - X 0 ω)) ≤
        exp (a^2/2) * b ω + C * ((b*d) ω) := by
      filter_upwards [hd t (by omega)] with ω hw
      rw [show a * (X (t+1) ω - X 0 ω) = a * d ω + a * (X t ω - X 0 ω) by unfold d; ring,
        exp_add]
      exact (mul_le_mul_of_nonneg_right (exp_chord a (d ω) hw) (show 0 ≤ b ω from
        (exp_pos _).le)).trans_eq (by unfold C; simp only [Pi.mul_apply]; ring)
    have hi' : Integrable (fun ω => exp (a^2/2) * b ω + C * ((b*d) ω)) μ :=
      (hb.const_mul _).add (hprod.const_mul _)
    have hx : Integrable (fun ω => exp (a * (X (t+1) ω - X 0 ω))) μ := by
      refine hi'.mono' ?_ ?_
      · exact (continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul
          (((h.stronglyMeasurable (t+1)).mono (F.le _)).sub
          ((h.stronglyMeasurable 0).mono (F.le _))))).aestronglyMeasurable
      · simpa only [Real.norm_of_nonneg (exp_pos _).le] using he
    refine ⟨hx,(integral_mono_ae hx hi' he).trans ?_⟩
    rw [integral_add (hb.const_mul _) (hprod.const_mul _),
      integral_const_mul, integral_const_mul, hz, mul_zero, add_zero, Nat.cast_succ, add_mul,
      one_mul, exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_right hm (exp_pos _).le

/-- One-sided Azuma with respect to any probability law. -/
theorem martingale_upper (h : MeasureTheory.Martingale X F μ)
    (hd : ∀ t < T, ∀ᵐ ω ∂μ, |X (t+1) ω - X t ω| ≤ 1) (hT : 0 < T)
    {c : ℝ} (hc : 0 ≤ c) :
    μ.real {ω | c < X T ω - X 0 ω} ≤ exp (-(c^2 / (2*T))) := by
  let a := c / T
  have ha : 0 ≤ a := by unfold a; positivity
  let S := {ω | c < X T ω - X 0 ω}
  have hs : MeasurableSet S := measurableSet_lt measurable_const
    (((h.stronglyMeasurable T).mono (F.le _)).measurable.sub
      ((h.stronglyMeasurable 0).mono (F.le _)).measurable)
  obtain ⟨hi,hm⟩ := martingale_mgf h hd a
  have hp (ω : Ω) : S.indicator (fun _ => exp (a*c)) ω ≤ exp (a * (X T ω - X 0 ω)) := by
    by_cases hw : ω ∈ S
    · rw [Set.indicator_of_mem hw]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt (show c < _ from hw)) ha)
    · rw [Set.indicator_of_notMem hw]
      exact (exp_pos _).le
  have hu := (integral_mono ((integrable_const _).indicator hs) hi hp).trans hm
  rw [integral_indicator_const _ hs, smul_eq_mul] at hu
  apply le_of_mul_le_mul_right _ (exp_pos (a*c))
  rw [← exp_add]
  exact hu.trans_eq (congrArg exp (by unfold a; field_simp; ring))

/-- Theorem 9.7 for an arbitrary real martingale. -/
theorem measure_azuma (h : MeasureTheory.Martingale X F μ)
    (hd : ∀ t < T, ∀ᵐ ω ∂μ, |X (t+1) ω - X t ω| ≤ 1) (hT : 0 < T)
    {c : ℝ} (hc : 0 ≤ c) :
    μ.real {ω | c < |X T ω - X 0 ω|} ≤ 2 * exp (-(c^2 / (2*T))) := by
  have hn := martingale_upper h.neg (T := T) (fun t ht => by
    filter_upwards [hd t ht] with ω hw
    simp only [Pi.neg_apply]
    rw [neg_sub_neg, abs_sub_comm]
    exact hw) hT hc
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (martingale_upper h hd hT hc) hn))
  intro ω hω
  simp only [Set.mem_ofPred, Set.mem_union, Pi.neg_apply] at hω ⊢
  by_contra! hcon
  exact not_lt_of_ge (abs_le.mpr ⟨by linarith, hcon.1⟩) hω

end LeanOCO.Chapter09
