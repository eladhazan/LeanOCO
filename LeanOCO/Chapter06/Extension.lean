module

public import LeanOCO.Chapter06.FKMBound
public import LeanOCO.Chapter12.Moreau

/-!
# Bandit losses defined only on the decision set

Theorem 6.9. Use the same infimal extension as the Moreau smoothing
exercise. All queries stay in K, so extending the losses preserves the
trajectory and its expected regret, including at boundary centers.
-/

@[expose] public section

namespace LeanOCO.Chapter06.FKM

open MeasureTheory Metric LeanOCO.Chapter02
open LeanOCO.Chapter12 (liftLoss liftLoss_min liftLoss_lipschitz liftLoss_convex)
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Set E} {G : ℝ≥0} {u x : E}

/-- The convex G-Lipschitz extension agrees with the original loss on K. -/
theorem extend_loss (hk : IsCompact K) (hne : K.Nonempty)
    {f : E → ℝ} (hf : ConvexOn ℝ K f) (hl : LipschitzOnWith G f K) :
    ConvexOn ℝ Set.univ (liftLoss K G f) ∧ LipschitzWith G (liftLoss K G f) ∧
      ∀ y ∈ K, liftLoss K G f y = f y := by
  refine ⟨liftLoss_convex hk hne hf hl, liftLoss_lipschitz hk hne hl, ?_⟩
  intro y hy
  obtain ⟨⟨z,hz,he⟩,hm⟩ := liftLoss_min hk hne hl y
  refine le_antisymm (by simpa using hm y hy) ?_
  have hi := hl.dist_le_mul y hy z hz
  rw [Real.dist_eq, dist_eq_norm] at hi
  linarith only [he, (abs_le.mp hi).2]

variable [MeasurableSpace E]

/-- The recursion depends only on the losses at feasible points. -/
theorem regret_eq_on (σ : Measure (sphere (0 : E) 1))
    (hc : Convex ℝ K) (hball : closedBall (0 : E) 1 ⊆ K)
    {δ η : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {p : E → E} (hp : ∀ y, p y ∈ shrink K δ) (hu : u ∈ K)
    {f g : ℕ → E → ℝ} (heq : ∀ t, ∀ y ∈ K, f t y = g t y)
    (t k : ℕ) (hx : x ∈ shrink K δ) :
    regret σ p δ η f u t k x = regret σ p δ η g u t k x := by
  induction k generalizing t x with
  | zero => simp only [regret]
  | succ k ih =>
    simp only [regret]
    apply integral_congr_ae
    filter_upwards with v
    have hq := heq t _ (query_feasible hc hball hδ hδ' hx v)
    have hs : step p δ η (f t) x v = step p δ η (g t) x v := by
      unfold step estimate
      rw [hq]
    have hnext : step p δ η (g t) x v ∈ shrink K δ := hp _
    rw [hq, heq t u hu, hs, ih (t+1) hnext]

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Theorem 6.9 with convexity, Lipschitzness and the loss bound only on K.
The coefficient here admits the printed estimate by normalized_coefficient. -/
theorem regret_tuned_on (hk : IsCompact K) (hc : Convex ℝ K)
    (hball : closedBall (0 : E) 1 ⊆ K)
    {T : ℕ} (hT : 0 < T) {D : ℝ} (hd : 0 < D) (hu : u ∈ K) (hD : ‖u‖ ≤ D)
    {f : ℕ → E → ℝ} (hcv : ∀ t, ConvexOn ℝ K (f t)) (hl : ∀ t, LipschitzOnWith G (f t) K)
    (hb : ∀ t, ∀ y ∈ K, |f t y| ≤ 1) :
    regret (uniformSphere μ) (projector hk hc hball (1/(T : ℝ)^(1/4:ℝ)))
      (1/(T : ℝ)^(1/4:ℝ)) (D / (Module.finrank ℝ E * (T : ℝ)^(3/4:ℝ))) f u 0 T 0 ≤
      (D * Module.finrank ℝ E + (3 + D) * G) * (T : ℝ)^(3/4:ℝ) := by
  let δ := 1/(T : ℝ)^(1/4:ℝ)
  let g := fun t => liftLoss K G (f t)
  have he := fun t => extend_loss hk ⟨u,hu⟩ (hcv t) (hl t)
  have heq : ∀ t, ∀ y ∈ K, f t y = g t y := fun t y hy => ((he t).2.2 y hy).symm
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by
    have hr : 1 ≤ (T : ℝ)^(1/4:ℝ) := Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)
    unfold δ
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hr)).2 (by simpa only [one_mul] using hr)
  have hp : ∀ y, projector hk hc hball δ y ∈ shrink K δ := by
    intro y
    exact (projection_spec ⟨0, zero_mem hball δ⟩ (hk.smul (1-δ)).isClosed
      (shrink_convex hc δ) y).mem
  have hcg : ∀ t, ConvexOn ℝ K (g t) := by
    intro t
    refine ⟨hc, ?_⟩
    intro a _ b _ r s hr hs hrs
    exact (he t).1.2 (Set.mem_univ a) (Set.mem_univ b) hr hs hrs
  have hbg : ∀ t, ∀ y ∈ K, |g t y| ≤ 1 := by
    intro t y hy
    rw [← heq t y hy]
    exact hb t y hy
  refine le_trans (le_of_eq (regret_eq_on (uniformSphere μ) hc hball hδ hδ' hp hu
    heq 0 T (zero_mem hball δ))) ?_
  exact regret_tuned μ hk hc hball hT hd hu hD hcg (fun t => (he t).2.1) hbg

end LeanOCO.Chapter06.FKM
