module

public import LeanOCO.Chapter02.Reduction

/-!
# General convex objectives by smoothing and regularization

Hazan, *Introduction to Online Convex Optimization*, §2.4.3.
Apply Algorithm 5 to the uniform ball average from Lemma 2.8.
The smoothed objective has a minimizer by compactness. The comparison
for the original objective is with any feasible point.
-/

@[expose] public section

namespace LeanOCO.Chapter02

open MeasureTheory
open scoped Gradient NNReal

private theorem balance_errors {d G D t q : ℝ} (hd : 1 ≤ d) (hG : 0 < G)
    (hD : 0 < D) (ht : 2 ≤ t) (hq : 0 < q) (hs : q ^ 2 = d * Real.log t / t) :
    G * D / t + d * G / (D * q) * D ^ 2 * Real.log t / t + 2 * (D * q) * G ≤
      4 * G * D * q := by
  have ht0 : 0 < t := by linarith
  have hsq : q ^ 2 * t = d * Real.log t := by rw [hs, div_mul_cancel₀ _ ht0.ne']
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at hl
  have hlog : 1 / 2 ≤ Real.log t := by
    linarith only [hl, Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht]
  have hhalf : 1 / 2 ≤ d * Real.log t :=
    hlog.trans (le_mul_of_one_le_left (by linarith only [hlog]) hd)
  have hqt : 1 ≤ q * t := by
    apply (sq_le_sq₀ zero_le_one (mul_pos hq ht0).le).mp
    calc
      (1 : ℝ) ^ 2 = (1 / 2) * 2 := by norm_num
      _ ≤ d * Real.log t * t := mul_le_mul hhalf ht (by norm_num) (by linarith only [hhalf])
      _ = (q * t) ^ 2 := by rw [← hsq]; ring
  have hstart : G * D / t ≤ G * D * q := by
    rw [div_le_iff₀ ht0, mul_assoc (G * D)]
    exact le_mul_of_one_le_right (by positivity) hqt
  have hcost : d * G / (D * q) * D ^ 2 * Real.log t / t = G * D * q := by
    rw [div_eq_iff ht0.ne', div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_iff (mul_pos hD hq).ne']
    calc
      _ = G * D ^ 2 * (d * Real.log t) := by ring
      _ = _ := by rw [← hsq]; ring
  linarith only [hcost, hstart]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The point returned after T projected updates on the regularized ball average. -/
noncomputable def combinedGD (proj : E → E) (f : E → ℝ) (a : E)
    (δ : ℝ) (G : ℝ≥0) (T : ℕ) : E :=
  let β := (Module.finrank ℝ E : ℝ) * G / δ
  let r := contractionRidge β T
  ridgeGD proj (∇ (ballSmooth μ δ f)) a (β + r) r T

variable [Nontrivial E] {proj : E → E} {K : Set E} {a u : E} {f : E → ℝ}
variable {G : ℝ≥0} {D δ : ℝ} {T : ℕ}

/-- Section 2.4.3 before the choice of radius. The initial gap is at most
GD, and approximation at the two endpoints costs at most 2δG. -/
theorem combinedGD_bound (hp : ∀ y, IsProjection K y (proj y))
    (hk : IsCompact K) (hc : Convex ℝ K) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hf : LipschitzWith G f) (hconv : ConvexOn ℝ Set.univ f)
    (hG : 0 < G) (hδ : 0 < δ) (hT : 2 ≤ T) (ha : a ∈ K) (hu : u ∈ K) :
    f (combinedGD μ proj f a δ G T) - f u ≤
      (G : ℝ) * D / T + (Module.finrank ℝ E : ℝ) * G / δ * D ^ 2 * Real.log T / T
        + 2 * δ * G := by
  have hLip := ballSmooth_lipschitz μ hδ hf
  obtain ⟨v, hv, hm⟩ := hk.exists_isMinOn ⟨a, ha⟩ hLip.continuous.continuousOn
  have hs := ballSmooth_strongOn μ hδ hf hc (strongConvexOn_zero.mpr hconv)
    (fun _ _ _ _ => Set.mem_univ _)
  have hr := (ballSmooth_smooth μ hδ hf).2.2
  have hdim : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hb : 0 < (Module.finrank ℝ E : ℝ) * G / δ := by positivity
  have hstep : ballSmooth μ δ f (combinedGD μ proj f a δ G T) - ballSmooth μ δ f v ≤
      (ballSmooth μ δ f a - ballSmooth μ δ f v) / T +
        (Module.finrank ℝ E : ℝ) * G / δ * D ^ 2 * Real.log T / T :=
    ridgeGD_contraction_rate hp hc hb hT (lowerModel_of_strong hs hr)
      (upperModel_of_remainder hr) ha hv hm (hd v hv a ha)
  have hdist := hLip.norm_sub_le a v
  rw [Real.norm_eq_abs] at hdist
  have hstart := (le_abs_self _).trans
    (hdist.trans (mul_le_mul_of_nonneg_left (hd a ha v hv) G.coe_nonneg))
  have hi := div_le_div_of_nonneg_right hstart (Nat.cast_nonneg (α := ℝ) T)
  have hu' := (abs_le.mp (ballSmooth_approx μ hδ hf u)).2
  have he := (abs_le.mp (ballSmooth_approx μ hδ hf (combinedGD μ proj f a δ G T))).1
  have hvu : ballSmooth μ δ f v ≤ ballSmooth μ δ f u := hm hu
  linarith only [hstep, hi, hu', he, hvu]

/-- Section 2.4.3. At radius D√(d log(T)/T) the error is at most
4GD√(d log(T)/T). No smoothness of the original objective is needed. -/
theorem combinedGD_rate (hp : ∀ y, IsProjection K y (proj y))
    (hk : IsCompact K) (hc : Convex ℝ K) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hf : LipschitzWith G f) (hconv : ConvexOn ℝ Set.univ f)
    (hG : 0 < G) (hD : 0 < D) (hT : 2 ≤ T) (ha : a ∈ K) (hu : u ∈ K) :
    let q := Real.sqrt ((Module.finrank ℝ E : ℝ) * Real.log T / T)
    f (combinedGD μ proj f a (D * q) G T) - f u ≤ 4 * (G : ℝ) * D * q := by
  have hdim : (1 : ℝ) ≤ Module.finrank ℝ E :=
    by exact_mod_cast (show 1 ≤ Module.finrank ℝ E from Module.finrank_pos)
  have ht : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : 0 < T := by omega
  have hd0 : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hlog := Real.log_pos (show (1 : ℝ) < T by linarith only [ht])
  have hq : 0 < Real.sqrt ((Module.finrank ℝ E : ℝ) * Real.log T / T) := by positivity
  exact (combinedGD_bound μ hp hk hc hd hf hconv hG (mul_pos hD hq) hT ha hu).trans
    (balance_errors hdim (show 0 < (G : ℝ) by positivity) hD ht hq
      (Real.sq_sqrt (by positivity)))

end LeanOCO.Chapter02
