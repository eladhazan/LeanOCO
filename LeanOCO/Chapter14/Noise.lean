module

public import LeanOCO.Chapter14.Potential
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fresh Gaussian perturbations in Algorithm 42

A measurable oracle with values in the compact decision set has integrable
cost. For losses fixed in advance, the expectation of the cumulative cost
under the product law is the sum of the single-round expectations.
-/

@[expose] public section

namespace LeanOCO.Chapter14

open MeasureTheory ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem oracle_integrable {K : Set E} {x : E → E} {f : E → ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hx : ∀ g, x g ∈ K) (hm : Measurable x) :
    Integrable (fun g => f (x g)) (stdGaussian E) := by
  have hx' : Measurable (fun g => (⟨x g, hx g⟩ : K)) := hm.subtype_mk
  have hfx : Measurable (fun g => f (x g)) := hf.domRestrict.measurable.comp hx'
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hf).isBounded.exists_norm_le
  exact Integrable.of_bound hfx.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun g => hC _ ⟨x g, hx g, rfl⟩)

omit [BorelSpace E] in
theorem expected_cumulative (T : ℕ) (q : ℕ → E → ℝ)
    (hi : ∀ t < T, Integrable (q t) (stdGaussian E)) :
    (∫ ω : Fin T → E, ∑ t : Fin T, q t.val (ω t) ∂Measure.pi (fun _ : Fin T => stdGaussian E)) =
      ∑ t ∈ Finset.range T, ∫ g, q t g ∂stdGaussian E := by
  let μ := fun _ : Fin T => stdGaussian E
  have h (t : Fin T) : Integrable (fun ω : Fin T → E => q t.val (ω t)) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := t) (hi t.val t.isLt)
  rw [integral_finsetSum _ (fun t _ => h t), ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun t _ =>
    integral_comp_eval (μ := μ) (i := t) (hi t.val t.isLt).aestronglyMeasurable

end LeanOCO.Chapter14
