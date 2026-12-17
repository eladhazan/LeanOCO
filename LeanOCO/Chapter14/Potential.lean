module

public import LeanOCO.Chapter05.GaussianMoment
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Gaussian potentials for the offline optimization oracle

Hazan, *Introduction to Online Convex Optimization*, §14.5, Theorem 14.9.
The support function of the decision set controls how much a larger Gaussian
perturbation can increase the expected value. Compactness suffices throughout.
-/

@[expose] public section

namespace LeanOCO.Chapter14

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {L : E → ℝ} {u : E} {s t : ℝ}

/-- Negative optimal perturbed cumulative cost. -/
noncomputable def V (K : Set E) (L : E → ℝ) (z : E) : ℝ :=
  sSup ((fun u => ⟪z, u⟫ - L u) '' K)

private theorem continuousOn_payoff (hL : ContinuousOn L K) (z : E) :
    ContinuousOn (fun u => ⟪z, u⟫ - L u) K :=
  (continuous_const.inner continuous_id).continuousOn.sub hL

theorem le_V (hK : IsCompact K) (hL : ContinuousOn L K) (hu : u ∈ K) (z : E) :
    ⟪z, u⟫ - L u ≤ V K L z :=
  le_csSup (hK.image_of_continuousOn (continuousOn_payoff hL z)).bddAbove ⟨u, hu, rfl⟩

theorem exists_V (hK : IsCompact K) (hn : K.Nonempty) (hL : ContinuousOn L K) (z : E) :
    ∃ u ∈ K, V K L z = ⟪z, u⟫ - L u := by
  obtain ⟨u, hu, hm⟩ := hK.exists_isMaxOn hn (continuousOn_payoff hL z)
  refine ⟨u, hu, le_antisymm (csSup_le (hn.image _) ?_) (le_V hK hL hu z)⟩
  rintro _ ⟨v, hv, rfl⟩
  exact isMaxOn_iff.mp hm v hv

/-- Even when the leader jumps, the optimal value is Lipschitz. -/
theorem lipschitz_V (hK : IsCompact K) (hn : K.Nonempty) (hL : ContinuousOn L K) :
    ∃ C : ℝ≥0, LipschitzWith C (V K L) := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  let C := B.toNNReal
  have step (z w : E) : V K L z - V K L w ≤ (C : ℝ) * ‖z - w‖ := by
    obtain ⟨u, hu, hv⟩ := exists_V hK hn hL z
    rw [hv]
    apply (sub_le_sub_left (le_V hK hL hu w) _).trans
    rw [sub_sub_sub_cancel_right, ← inner_sub_left]
    apply (real_inner_le_norm _ _).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB u hu).trans (Real.le_coe_toNNReal B)) (norm_nonneg _)
  refine ⟨C, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  exact ⟨step z w, by rw [norm_sub_rev]; exact step w z⟩

theorem continuous_V (hK : IsCompact K) (hn : K.Nonempty) (hL : ContinuousOn L K) :
    Continuous (V K L) :=
  (lipschitz_V hK hn hL).choose_spec.continuous

private theorem integrable_comp_V (hK : IsCompact K) (hn : K.Nonempty)
    (hL : ContinuousOn L K) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → E} (hf : Integrable f μ) :
    Integrable (fun ω => V K L (f ω)) μ := by
  obtain ⟨C, hc⟩ := lipschitz_V hK hn hL
  refine ((integrable_const ‖V K L 0‖).add (hf.norm.const_mul (C : ℝ))).mono'
    (hc.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  refine (norm_le_norm_add_norm_sub' (V K L (f ω)) (V K L 0)).trans (add_le_add_right ?_ _)
  simpa only [dist_eq_norm, sub_zero] using hc.dist_le_mul (f ω) 0

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Expected optimal value at a given perturbation scale. -/
noncomputable def Φ (K : Set E) (L : E → ℝ) (s : ℝ) : ℝ :=
  ∫ g, V K L (s • g) ∂stdGaussian E

/-- Gaussian width of the decision set. -/
noncomputable def W (K : Set E) : ℝ :=
  Φ K (fun _ => 0) 1

private theorem integrable_scale (s : ℝ) :
    Integrable (fun g : E => s • g) (stdGaussian E) :=
  Integrable.smul s (show Integrable id (stdGaussian E) from IsGaussian.integrable_id)

theorem integrable_V (hK : IsCompact K) (hn : K.Nonempty) (hL : ContinuousOn L K) (s : ℝ) :
    Integrable (fun g => V K L (s • g)) (stdGaussian E) :=
  integrable_comp_V hK hn hL (integrable_scale s)

theorem integrable_V_add (hK : IsCompact K) (hn : K.Nonempty) (hL : ContinuousOn L K)
    (z : E) (s : ℝ) : Integrable (fun g => V K L (z + s • g)) (stdGaussian E) :=
  integrable_comp_V hK hn hL ((integrable_const z).add (integrable_scale s))

theorem integrable_V_prod (hK : IsCompact K) (hn : K.Nonempty) (hL : ContinuousOn L K)
    (a b : ℝ) : Integrable (fun p : E × E => V K L (a • p.1 + b • p.2))
      ((stdGaussian E).prod (stdGaussian E)) :=
  integrable_comp_V hK hn hL (((integrable_scale a).comp_fst (stdGaussian E)).add
    ((integrable_scale b).comp_snd (stdGaussian E)))

/-- A fixed comparator has zero expected perturbation. -/
theorem le_Φ (hK : IsCompact K) (hn : K.Nonempty) (hL : ContinuousOn L K)
    (hu : u ∈ K) (s : ℝ) : -L u ≤ Φ K L s := by
  have hi := (integrable_scale (E := E) s).const_inner (𝕜 := ℝ) u
  calc
    -L u = ∫ g, (⟪u, s • g⟫ - L u) ∂stdGaussian E := by
      rw [integral_sub hi (integrable_const _), integral_inner (integrable_scale s),
        integral_smul, integral_id_stdGaussian]
      simp
    _ ≤ _ := by
      refine integral_mono (hi.sub (integrable_const _)) (integrable_V hK hn hL s) fun g => ?_
      rw [real_inner_comm]
      exact le_V hK hL hu _

theorem W_nonneg (hK : IsCompact K) (hn : K.Nonempty) : 0 ≤ W K := by
  obtain ⟨u, hu⟩ := hn
  simpa only [W, neg_zero] using
    le_Φ hK ⟨u, hu⟩ (L := fun _ => 0) continuousOn_const hu 1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem V_zero_smul (hK : IsCompact K) (hn : K.Nonempty) (hs : 0 ≤ s) (g : E) :
    V K (fun _ => 0) (s • g) = s * V K (fun _ => 0) g := by
  obtain ⟨u, hu, hv⟩ := exists_V hK hn (L := fun _ => 0) continuousOn_const (s • g)
  obtain ⟨v, hv', he⟩ := exists_V hK hn (L := fun _ => 0) continuousOn_const g
  have h₁ := le_V hK (L := fun _ => 0) continuousOn_const hu g
  have h₂ := le_V hK (L := fun _ => 0) continuousOn_const hv' (s • g)
  simp only [real_inner_smul_left, sub_zero] at hv he h₁ h₂
  exact le_antisymm (hv.trans_le (mul_le_mul_of_nonneg_left h₁ hs))
    (by rw [he]; exact h₂)

omit [BorelSpace E] in
private theorem W_eq (K : Set E) :
    W K = ∫ g, V K (fun _ => 0) g ∂stdGaussian E := by
  simp only [W, Φ, one_smul]

omit [BorelSpace E] in
theorem Φ_zero (hK : IsCompact K) (hn : K.Nonempty) (hs : 0 ≤ s) :
    Φ K (fun _ => 0) s = s * W K := by
  simp only [Φ, W_eq, V_zero_smul hK hn hs, integral_const_mul]

/-- The increase in the smoothed value is bounded by the increase in
scale times the width, irrespective of the losses. -/
theorem Φ_growth (hK : IsCompact K) (hn : K.Nonempty) (hL : ContinuousOn L K)
    (hst : s ≤ t) : Φ K L t ≤ Φ K L s + (t - s) * W K := by
  rw [← Φ_zero hK hn (sub_nonneg.mpr hst)]
  unfold Φ
  have hi := integrable_V hK hn (L := fun _ => 0) continuousOn_const (t-s)
  rw [← integral_add (integrable_V hK hn hL s) hi]
  refine integral_mono (integrable_V hK hn hL t) ((integrable_V hK hn hL s).add hi) fun g => ?_
  obtain ⟨u, hu, hv⟩ := exists_V hK hn hL (t • g)
  rw [hv]
  apply le_trans _ (add_le_add (le_V hK hL hu (s • g))
    (le_V hK (L := fun _ => 0) continuousOn_const hu ((t-s) • g)))
  simp only [real_inner_smul_left, sub_zero]
  exact le_of_eq (by ring)

/-- Symmetry bounds the mean support by half the expected range. -/
private theorem width_bound (hK : IsCompact K) (hn : K.Nonempty)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) :
    W K ≤ D * Real.sqrt (Module.finrank ℝ E) / 2 := by
  let S := V K (fun _ => 0)
  have symm : (∫ g, S (-g) ∂stdGaussian E) = W K := by
    rw [W_eq]
    let neg := LinearIsometryEquiv.neg ℝ (E := E)
    have he := integral_map (μ := stdGaussian E) neg.continuous.measurable.aemeasurable
      (show AEStronglyMeasurable S ((stdGaussian E).map neg) from
        (continuous_V hK hn continuousOn_const).aestronglyMeasurable)
    rw [stdGaussian_map] at he
    exact he.symm
  have hi : Integrable S (stdGaussian E) := by
    simpa only [one_smul] using integrable_V hK hn (L := fun _ => 0) continuousOn_const 1
  have hj : Integrable (fun g => S (-g)) (stdGaussian E) := by
    simpa only [neg_smul, one_smul] using
      integrable_V hK hn (L := fun _ => 0) continuousOn_const (-1)
  have bound : W K + W K ≤ D * Real.sqrt (Module.finrank ℝ E) := calc
    W K + W K = ∫ g, (S g + S (-g)) ∂stdGaussian E := by
      rw [integral_add hi hj, symm, ← W_eq]
    _ ≤ ∫ g, D * ‖g‖ ∂stdGaussian E := by
      refine integral_mono (hi.add hj) (IsGaussian.integrable_id.norm.const_mul D) fun g => ?_
      obtain ⟨x, hx, h₁⟩ := exists_V hK hn (L := fun _ => 0) continuousOn_const g
      obtain ⟨y, hy, h₂⟩ := exists_V hK hn (L := fun _ => 0) continuousOn_const (-g)
      dsimp only [S]
      rw [h₁, h₂, sub_zero, sub_zero, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right,
        mul_comm D]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hdiam x hx y hy) (norm_nonneg _))
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (Chapter05.FPL.gaussian_moment E) hD
  linarith only [bound]

theorem W_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hn : K.Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D) :
    W K ≤ D * Real.sqrt d / 2 := by
  simpa only [finrank_euclideanSpace_fin] using width_bound hK hn hD hdiam

end LeanOCO.Chapter14
