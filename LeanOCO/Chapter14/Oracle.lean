module

public import LeanOCO.Chapter14.Comparison
public import LeanOCO.Chapter14.Noise
public import LeanOCO.Chapter14.Finite

/-!
# Standard regret with an offline optimization oracle

Hazan, *Introduction to Online Convex Optimization*, §14.5.
Lean round t corresponds to round t + 1 in the book. The losses are
fixed before the independent Gaussian draws. The oracle minimizes
the perturbed **sum** of past losses, up to an additive error.
-/

@[expose] public section

namespace LeanOCO.Chapter14

open Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {T : ℕ} {K : Set E} {f : ℕ → E → ℝ} {x : ℕ → E → E}
  {G D σ : ℝ} {ε : ℕ → ℝ}

/-- The objective before revealing cost t. -/
def pastCost (f : ℕ → E → ℝ) (t : ℕ) (u : E) : ℝ := ∑ i ∈ range t, f i u

/-- Algorithm 42 and (14.3). Each x t is the response to a single
perturbation. Its oracle guarantee is against every feasible decision.
This specification permits arbitrary measurable choices among ties. -/
structure IsPerturbedLeader (K : Set E) (f : ℕ → E → ℝ) (T : ℕ)
    (σ : ℝ) (ε : ℕ → ℝ) (x : ℕ → E → E) : Prop where
  measurable : ∀ t < T, Measurable (x t)
  feasible : ∀ t < T, ∀ g, x t g ∈ K
  oracle : ∀ t < T, ∀ g, ∀ u ∈ K,
    pastCost f t (x t g) - ⟪σ • g, x t g⟫ ≤ pastCost f t u - ⟪σ • g, u⟫ + ε t

/-- Expected cumulative loss under fresh independent Gaussians,
less the minimum cumulative loss of a fixed decision in hindsight. -/
def expectedRegret (K : Set E) (f : ℕ → E → ℝ) (x : ℕ → E → E) (T : ℕ) : ℝ :=
  (∫ ω : Fin T → E, ∑ t : Fin T, f t.val (x t.val (ω t))
    ∂Measure.pi (fun _ : Fin T => stdGaussian E)) - sInf (pastCost f T '' K)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_loss (hG : 0 < G)
    (hlip : ∀ t < T, ∀ u ∈ K, ∀ v ∈ K, |f t u - f t v| ≤ G * ‖u - v‖)
    (t : ℕ) (ht : t < T) : ContinuousOn (f t) K := by
  apply LipschitzOnWith.continuousOn (K := ⟨G, hG.le⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [Real.dist_eq, dist_eq_norm]
  exact hlip t ht u hu v hv

private theorem scale_growth (hK : IsCompact K) (hn : K.Nonempty)
    {L : E → ℝ} (hL : ContinuousOn L K) (hσ : 0 < σ) (G : ℝ) :
    Φ K L (Real.sqrt (σ ^ 2 + 4 * G ^ 2)) ≤ Φ K L σ + 2 * G ^ 2 / σ * W K := by
  have hlo : σ ≤ Real.sqrt (σ ^ 2 + 4 * G ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg G])
  have hhi : Real.sqrt (σ ^ 2 + 4 * G ^ 2) ≤ σ + 2 * G ^ 2 / σ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have he : σ * (2 * G ^ 2 / σ) = 2 * G ^ 2 := by field_simp
    nlinarith only [he, sq_nonneg (2 * G ^ 2 / σ)]
  exact (Φ_growth hK hn hL hlo).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by linarith only [hhi]) (W_nonneg hK hn)))

/-- The untuned bound in terms of Gaussian width. The optimum subtracted
in expectedRegret is attained by compactness, even for non-convex K. -/
theorem oracle_regret_width (hK : IsCompact K) (hn : K.Nonempty)
    (hG : 0 < G) (hσ : 0 < σ)
    (hlip : ∀ t < T, ∀ u ∈ K, ∀ v ∈ K, |f t u - f t v| ≤ G * ‖u - v‖)
    (hx : IsPerturbedLeader K f T σ ε x) :
    expectedRegret K f x T ≤
      (σ + 4 * G ^ 2 * T / σ) * W K + ∑ t ∈ range T, ε t := by
  have hc := continuous_loss hG hlip
  have hL (t : ℕ) (ht : t ≤ T) : ContinuousOn (pastCost f t) K :=
    continuousOn_finsetSum _ (fun i hi => hc i (lt_of_lt_of_le (mem_range.mp hi) ht))
  have hi (t : ℕ) (ht : t < T) : Integrable (fun g => f t (x t g)) (stdGaussian E) :=
    oracle_integrable hK (hc t ht) (hx.feasible t ht) (hx.measurable t ht)
  let P := fun t => Φ K (pastCost f t) σ
  have step (t : ℕ) (ht : t ∈ range T) :
      (∫ g, f t (x t g) ∂stdGaussian E) ≤
        P t - P (t+1) + 4 * G ^ 2 / σ * W K + ε t := by
    have ht' := mem_range.mp ht
    have h := gaussian_comparison hK hn (hL t ht'.le) (hc t ht') hG.le
      (fun u hu v hv => (le_abs_self _).trans (hlip t ht' u hu v hv))
      (hx.feasible t ht') (hi t ht') (hx.oracle t ht')
    have hs : pastCost f (t+1) = pastCost f t + f t := by
      ext u
      simp [pastCost, sum_range_succ]
    rw [← hs] at h
    dsimp [P]
    have hg := scale_growth hK hn (hL t ht'.le) hσ G
    simp only [div_eq_mul_inv] at hg ⊢
    linarith only [h, hg]
  have hsum := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_range_sub', sum_const, card_range,
    nsmul_eq_mul] at hsum
  have hzero : P 0 = σ * W K := by
    have he : pastCost f 0 = (fun _ => 0) := by ext; simp [pastCost]
    dsimp [P]
    rw [he, Φ_zero hK hn hσ.le]
  obtain ⟨u, hu, huval⟩ := (hK.image_of_continuousOn
    (hL T le_rfl)).isLeast_sInf (hn.image _ ) |>.1
  have hlast : -sInf (pastCost f T '' K) ≤ P T := by
    rw [← huval]
    exact le_Φ hK hn (hL T le_rfl) hu σ
  unfold expectedRegret
  rw [expected_cumulative T (fun t g => f t (x t g)) hi]
  simp only [div_eq_mul_inv] at hsum ⊢
  linarith only [hsum, hzero, hlast]

theorem oracle_regret_tuned (hK : IsCompact K) (hn : K.Nonempty) (hT : 0 < T)
    (hG : 0 < G)
    (hlip : ∀ t < T, ∀ u ∈ K, ∀ v ∈ K, |f t u - f t v| ≤ G * ‖u - v‖)
    (hx : IsPerturbedLeader K f T (2 * G * Real.sqrt T) ε x) :
    expectedRegret K f x T ≤ 4 * G * Real.sqrt T * W K + ∑ t ∈ range T, ε t := by
  have he : 4 * G ^ 2 * T / (2 * G * Real.sqrt T) = 2 * G * Real.sqrt T := by
    apply (div_eq_iff (by positivity)).mpr
    rw [← sq, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have h := oracle_regret_width hK hn hG (by positivity) hlip hx
  rwa [he, show 2 * G * Real.sqrt T + 2 * G * Real.sqrt T =
    4 * G * Real.sqrt T by ring] at h

/-- Theorem 14.9. A measurable approximate offline oracle for the perturbed
sum suffices for standard regret. Neither losses nor decisions require
convexity, and no smoothness assumption is used. -/
theorem oracle_regret {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hK : IsCompact K) (hn : K.Nonempty) (hT : 0 < T) (hG : 0 < G)
    (hdiam : ∀ u ∈ K, ∀ v ∈ K, ‖u - v‖ ≤ D)
    (hlip : ∀ t < T, ∀ u ∈ K, ∀ v ∈ K, |f t u - f t v| ≤ G * ‖u - v‖)
    (hx : IsPerturbedLeader K f T (2 * G * Real.sqrt T) ε x) :
    expectedRegret K f x T ≤ 2 * G * D * Real.sqrt ((d : ℝ) * T) +
      ∑ t ∈ range T, ε t := by
  obtain ⟨u, hu⟩ := hn
  have hD := (norm_nonneg _).trans (hdiam u hu u hu)
  have hW := W_le hK ⟨u, hu⟩ hD hdiam
  refine (oracle_regret_tuned hK ⟨u, hu⟩ hT hG hlip hx).trans (add_le_add ?_ le_rfl)
  rw [Real.sqrt_mul (by positivity)]
  exact (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 4 * G * Real.sqrt T)).trans_eq
    (by ring)

/-- Exercise 14.3. An exact oracle for a finite collection of networks. -/
theorem finite_oracle_regret (s : Finset E) (hs : s.Nonempty)
    (hT : 0 < T) (hG : 0 < G) (hD : 0 ≤ D)
    (hdiam : ∀ u ∈ s, ∀ v ∈ s, ‖u - v‖ ≤ D)
    (hlip : ∀ t < T, ∀ u ∈ s, ∀ v ∈ s, |f t u - f t v| ≤ G * ‖u - v‖)
    (hx : IsPerturbedLeader (s : Set E) f T (2 * G * Real.sqrt T) (fun _ => 0) x) :
    expectedRegret (s : Set E) f x T ≤
      4 * G * D * Real.sqrt (2 * T * Real.log s.card) := by
  have h := oracle_regret_tuned s.finite_toSet.isCompact hs hT hG hlip hx
  rw [sum_const_zero, add_zero] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (W_finite_le s hs hD hdiam)
    (by positivity : 0 ≤ 4 * G * Real.sqrt T)).trans_eq ?_)
  rw [show 2 * (T : ℝ) * Real.log s.card = T * (2 * Real.log s.card) by ring,
    Real.sqrt_mul (Nat.cast_nonneg T)]
  ring

/-- Algorithm 42 implemented from an offline solver. The three arguments
to the solver are the round, the past objective and the linear perturbation. -/
def oraclePlay (solve : ℕ → (E → ℝ) → E → E) (σ : ℝ) (f : ℕ → E → ℝ) (t : ℕ) (g : E) : E :=
  solve t (pastCost f t) (σ • g)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem oraclePlay_causal (solve : ℕ → (E → ℝ) → E → E) (σ : ℝ)
    {f' : ℕ → E → ℝ} {t : ℕ} (hh : ∀ i < t, f i = f' i) :
    oraclePlay solve σ f t = oraclePlay solve σ f' t := by
  have he : pastCost f t = pastCost f' t := by
    ext u
    exact sum_congr rfl (fun i hi => congrFun (hh i (mem_range.mp hi)) u)
  funext g
  rw [oraclePlay, oraclePlay, he]

/-- A single approximate solver response per round satisfies the run
specification, provided its tie rule is measurable in the perturbation. -/
theorem oraclePlay_spec (solve : ℕ → (E → ℝ) → E → E) (σ : ℝ)
    (hm : ∀ t < T, Measurable (solve t (pastCost f t)))
    (hs : ∀ t < T, ∀ z, solve t (pastCost f t) z ∈ K ∧
      ∀ u ∈ K, pastCost f t (solve t (pastCost f t) z) - ⟪z, solve t (pastCost f t) z⟫ ≤
        pastCost f t u - ⟪z, u⟫ + ε t) :
    IsPerturbedLeader K f T σ ε (oraclePlay solve σ f) := by
  refine ⟨fun t ht => ?_, fun t ht g => (hs t ht (σ • g)).1,
    fun t ht g => (hs t ht (σ • g)).2⟩
  exact (hm t ht).comp (measurable_const.smul measurable_id)

/-- Choosing tolerance 1 / √t on the sum costs at most 2√T in total.
Here t is zero-based, so the first tolerance is one. -/
theorem error_budget (he : ∀ t < T, ε t ≤ 1 / Real.sqrt ((t : ℝ) + 1)) :
    ∑ t ∈ range T, ε t ≤ 2 * Real.sqrt T := by
  have hs (t : ℕ) (ht : t ∈ range T) :
      ε t ≤ 2 * Real.sqrt (↑(t + 1 : ℕ)) - 2 * Real.sqrt t := by
    refine (he t (mem_range.mp ht)).trans ?_
    rw [Nat.cast_succ]
    apply (div_le_iff₀ (show 0 < Real.sqrt ((t : ℝ) + 1) by positivity)).mpr
    linarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1),
      Real.sq_sqrt (Nat.cast_nonneg t),
      sq_nonneg (Real.sqrt ((t : ℝ) + 1) - Real.sqrt t)]
  have h := sum_le_sum hs
  rw [sum_range_sub (fun t => 2 * Real.sqrt t)] at h
  simpa using h

end

end LeanOCO.Chapter14
