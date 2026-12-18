module

public import LeanOCO.Chapter09.MeasureCompression
public import Mathlib.Data.Finset.Sort

/-!
# A common decoder and the learner it induces

Definition 9.8 and the consequence of Theorem 9.9. The decoder sees
k labeled examples in their original order, without their indices.
A single selection rule works for every law compressed by that decoder.
-/

@[expose] public section

namespace LeanOCO.Chapter09

open Finset MeasureTheory

variable {Z H : Type*} {m k : ℕ}

/-- Apply the decoder to the examples at k distinct positions in increasing
order. A default makes the function total for other cardinalities. -/
noncomputable def readSubset (decode : (Fin k → Z) → H) (fallback : H)
    (I : Finset (Fin m)) (a : I → Z) : H :=
  if h : I.card = k then decode (fun j => a (I.orderIsoOfFin h j)) else fallback

/-- The selected positions must decode to a hypothesis making no errors
on the whole sample. The error set records the zero-one loss. -/
def FitsSubset (decode : (Fin k → Z) → H) (fallback : H) (err : H → Set Z)
    (s : Fin m → Z) (I : Finset (Fin m)) : Prop :=
  I.card = k ∧ ∀ i, s i ∉ err (readSubset decode fallback I (fun j => s j))

/-- The rule is independent of the data law. -/
noncomputable def subsetLearner (decode : (Fin k → Z) → H) (fallback : H)
    (err : H → Set Z) (s : Fin m → Z) : H := by
  classical
  exact if h : ∃ I, FitsSubset decode fallback err s I then
    readSubset decode fallback h.choose (fun j => s j) else fallback

variable [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

/-- Definition 9.8. Every sample size greater than k admits a consistent
subset almost surely. The fallback is immaterial on subsets of size k. -/
def CompressesLaw (decode : (Fin k → Z) → H) (fallback : H) (err : H → Set Z) : Prop :=
  ∀ n : ℕ, k < n → ∀ᵐ s ∂Measure.pi (fun _ : Fin n => μ),
    ∃ I, FitsSubset decode fallback err s I

/-- A fixed decoder gives the same learner for every realizable law to
which the compression assumption applies. No properness is required. -/
theorem subsetLearner_bound (decode : (Fin k → Z) → H) (fallback : H) (err : H → Set Z)
    (hc : CompressesLaw μ decode fallback err)
    (hs : ∀ h, MeasurableSet (err h)) (hk : 0 < k) (hm : k < m)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hb : ∀ I : Finset (Fin m), I.card = k → MeasurableSet
      (compressionBad μ I (fun a => err (readSubset decode fallback I a))
        (8*k*Real.log (m/δ)/m))) :
    (Measure.pi (fun _ : Fin m => μ)).real
      {s | 8*k*Real.log (m/δ)/m < μ.real (err (subsetLearner decode fallback err s))} ≤ δ := by
  classical
  refine le_trans ?_ (measure_compression_book μ
    (fun I a => err (readSubset decode fallback I a)) (fun I a => hs _) hk hm hd hd' hb)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hc m hm] with s h
  intro hbad
  change 8*k*Real.log (m/δ)/m < μ.real (err (subsetLearner decode fallback err s)) at hbad
  rw [subsetLearner, dite_eq_left h] at hbad
  exact ⟨h.choose, h.choose_spec.1, hbad, h.choose_spec.2⟩

end LeanOCO.Chapter09
