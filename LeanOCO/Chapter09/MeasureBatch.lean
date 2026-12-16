module

public import LeanOCO.Chapter09.MeasureAzuma
public import LeanOCO.Chapter03.SGD

/-!
# Online-to-batch conversion with a general filtration

We use the two sampling gaps of Theorem 9.5. The information available
before round t is F t. Each new gap has conditional mean zero given this
information. The two gaps may depend on the very same observation.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset MeasureTheory Real Filter
open scoped MeasureTheory

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filtration ℕ m} {T : ℕ}

/-- A bounded sampling gap revealed at the end of each round. -/
structure SamplingGap (μ : Measure Ω) (F : Filtration ℕ m) (g : ℕ → Ω → ℝ) : Prop where
  observed : ∀ t, StronglyMeasurable[F (t+1)] (g t)
  integrable : ∀ t, Integrable (g t) μ
  centered : ∀ t, μ[g t | F t] =ᵐ[μ] 0
  bounded : ∀ t, ∀ᵐ ω ∂μ, |g t ω| ≤ 1

/-- The population risk is known just before the fresh draw. The observed
loss has this risk as its conditional mean, allowing adaptive decisions. -/
theorem SamplingGap.of_conditional_risk {r y : ℕ → Ω → ℝ}
    (hr : ∀ t, StronglyMeasurable[F t] (r t))
    (hy : ∀ t, StronglyMeasurable[F (t+1)] (y t))
    (ir : ∀ t, Integrable (r t) μ) (iy : ∀ t, Integrable (y t) μ)
    (er : ∀ t, μ[y t | F t] =ᵐ[μ] r t)
    (br : ∀ t, ∀ᵐ ω ∂μ, r t ω ∈ Set.Icc (0 : ℝ) 1)
    (by' : ∀ t, ∀ᵐ ω ∂μ, y t ω ∈ Set.Icc (0 : ℝ) 1) :
    SamplingGap μ F (fun t ω => r t ω - y t ω) where
  observed t := ((hr t).mono (F.mono (Nat.le_succ t))).sub (hy t)
  integrable t := (ir t).sub (iy t)
  centered t := by
    refine (condExp_sub (ir t) (iy t) (F t)).trans ?_
    rw [condExp_of_stronglyMeasurable (F.le t) (hr t) (ir t)]
    filter_upwards [er t] with ω hw
    simp only [Pi.sub_apply, hw, sub_self, Pi.zero_apply]
  bounded t := by
    filter_upwards [br t, by' t] with ω h₁ h₂
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩

variable {g : ℕ → Ω → ℝ}

/-- The process starts at zero and the conditioning uses the full history. -/
theorem SamplingGap.partialSums (h : SamplingGap μ F g) :
    MeasureTheory.Martingale (fun n ω => ∑ i ∈ range n, g i ω) F μ := by
  apply martingale_of_condExp_sub_eq_zero_nat
  · intro n
    refine Finset.stronglyMeasurable_fun_sum (f := g) (range n) fun i hi => ?_
    exact (h.observed i).mono (F.mono (Nat.succ_le_of_lt (mem_range.mp hi)))
  · intro n
    exact integrable_finsetSum _ (fun i _ => h.integrable i)
  · intro n
    have eq : (fun ω => ∑ i ∈ range (n+1), g i ω) -
        (fun ω => ∑ i ∈ range n, g i ω) = g n := by
      funext ω
      simp only [Pi.sub_apply, sum_range_succ, add_sub_cancel_left]
    rw [eq]
    exact h.centered n

/-- Apply the two one-sided bounds at the same threshold. -/
theorem two_gap_tail {d : ℕ → Ω → ℝ} (h : SamplingGap μ F g) (hd : SamplingGap μ F d)
    (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | T * a < (∑ i ∈ range T, g i ω) - ∑ i ∈ range T, d i ω} ≤
      2 * exp (-(T * a^2 / 8)) := by
  have hc : 0 ≤ T * a / 2 := by positivity
  have hu := martingale_upper h.partialSums (fun t _ => by
    simpa only [sum_range_succ, add_sub_cancel_left] using h.bounded t) hT hc
  have hl := martingale_upper hd.partialSums.neg (fun t _ => by
    filter_upwards [hd.bounded t] with ω hw
    change |-(∑ i ∈ range (t + 1), d i ω) - -(∑ i ∈ range t, d i ω)| ≤ 1
    rw [neg_sub_neg, abs_sub_comm, sum_range_succ, add_sub_cancel_left]
    exact hw) hT hc
  have he : (T * a / 2)^2 / (2 * T) = T * a^2 / 8 := by field_simp; ring
  rw [two_mul, ← he]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hu hl))
  intro ω hω
  simp only [Set.mem_ofPred, Set.mem_union, Pi.neg_apply, range_zero, sum_empty,
    sub_zero, neg_zero] at hω ⊢
  by_contra! hcon
  linarith

/-- Theorem 9.5 for general sample spaces. The losses along the run and
at the comparator have the respective population risks as conditional
means, as expressed by the two sampling gaps. -/
theorem measure_online_to_batch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {L : E → ℝ} (hc : ConvexOn ℝ K L) (x : Ω → ℕ → E) (u : E)
    (obs : ℕ → Ω → E → ℝ) (hm : ∀ ω t, t < T → x ω t ∈ K)
    (hx : SamplingGap μ F (fun t ω => L (x ω t) - obs t ω (x ω t)))
    (hu : SamplingGap μ F (fun t ω => L u - obs t ω u))
    {R : ℝ} (hr : ∀ ω, (∑ t ∈ range T, (obs t ω (x ω t) - obs t ω u)) ≤ R)
    (hT : 0 < T) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    μ.real {ω | L u + R/T + √(8 * log (2/δ) / T) <
      L (Chapter03.sgdAverage T (x ω))} ≤ δ := by
  have hpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hl := log_nonneg (show 1 ≤ 2/δ from (le_div_iff₀ hd).2 (by linarith))
  refine le_trans (measureReal_mono ?_) ((two_gap_tail hx hu hT
    (sqrt_nonneg (8 * log (2/δ) / T))).trans_eq ?_)
  · intro ω hω
    have hj := Chapter03.jensen_gap hc hT (hm ω) u
    have hh := mul_lt_mul_of_pos_left (show L u + R/T + √(8 * log (2/δ) / T) <
      L (Chapter03.sgdAverage T (x ω)) from hω) hpos
    rw [mul_add, mul_add, mul_div_cancel₀ _ hpos.ne'] at hh
    have he := hr ω
    simp only [Set.mem_ofPred, sum_sub_distrib] at hj he ⊢
    linarith only [hh, hj, he]
  · rw [sq_sqrt (by positivity), mul_div_cancel₀ _ hpos.ne',
      mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0), exp_neg,
      exp_log (by positivity), inv_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The accuracy form of Theorem 9.5. Both the regret and the sampling
term are at most half the allowed error. -/
theorem measure_online_confidence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {L : E → ℝ} (hc : ConvexOn ℝ K L) (x : Ω → ℕ → E) (u : E)
    (obs : ℕ → Ω → E → ℝ) (hm : ∀ ω t, t < T → x ω t ∈ K)
    (hx : SamplingGap μ F (fun t ω => L (x ω t) - obs t ω (x ω t)))
    (hu : SamplingGap μ F (fun t ω => L u - obs t ω u))
    {R : ℝ} (hr : ∀ ω, (∑ t ∈ range T, (obs t ω (x ω t) - obs t ω u)) ≤ R)
    (hT : 0 < T) {δ ε : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε)
    (hR : R/T ≤ ε/2) (hs : 32 * log (2/δ) / ε^2 ≤ T) :
    μ.real {ω | L u + ε < L (Chapter03.sgdAverage T (x ω))} ≤ δ := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hb : √(8 * log (2/δ) / T) ≤ ε/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ ht).mpr ?_⟩
    rw [div_le_iff₀ (by positivity)] at hs
    linarith only [hs]
  refine le_trans (measureReal_mono ?_) (measure_online_to_batch hc x u obs hm hx hu hr hT hd hd')
  intro ω hω
  exact lt_of_le_of_lt (by linarith only [hR, hb] :
    L u + R/T + √(8 * log (2/δ) / T) ≤ L u + ε) hω

end LeanOCO.Chapter09
