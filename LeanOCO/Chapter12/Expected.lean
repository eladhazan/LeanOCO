module

public import LeanOCO.Chapter12.Independent
public import LeanOCO.Chapter12.Boost

/-!
# Expected regret of Algorithm 36

Section 12.2.2. The contexts, losses and comparison policy are fixed.
Only the linear part of the smoothness step uses independence. The
remaining inequalities are the same as in the deterministic analysis.
-/

@[expose] public section

namespace LeanOCO.Chapter12.Randomized

open Finset MeasureTheory LeanOCO.Chapter02 LeanOCO.Chapter07 LeanOCO.Chapter09
open scoped NNReal

variable {Ω S : Type*} [Fintype Ω] [Fintype S] {P : Ω → ℝ} {p : ℕ → S → ℝ}
variable {seed : ℕ → Ω → S} {N T : ℕ}
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : ℕ → S → Learner A E} {K : Set E} {c : E}
variable {γ D L R β : ℝ} {H : Set (A → E)} {h : A → E}
variable {F : ℕ → E → ℝ} {g : ℕ → E → E}

/-- Lemma 12.5 in expectation for independent copies. -/
theorem smooth_regret_mean (hp : Independent P p seed N)
    (hw : ∀ i < N, IsWeakInMean (W i) (p i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hγ : 0 < γ) (hB : 0 < L*D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (hb : 0 ≤ β)
    (hm : Models F g L β T) (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) :
    (∑ ω, P ω * ∑ t ∈ range T,
      (F t (cascade (copies W seed ω) a c γ (L*D) g N t) - F t (h (a t)))) ≤
      2 * β * D^2 * T / (γ^2 * N) + L * D * R / γ := by
  let r : Law Ω := ⟨P, hp.nonneg, hp.total⟩
  let x ω := cascade (copies W seed ω) a c γ (L*D) g
  let gap i ω := ∑ t ∈ range T, (F t (x ω i t) - F t (h (a t)))
  refine gap_rate (T := T) (γ := γ) (D := D) hb hN (fun i => r.avg (gap i)) (L*D*R/γ) ?_
  intro i hi
  let v ω t := g t (x ω i t)
  let w ω := response (copies W seed ω i) a (normalize (L*D) (v ω))
  let lin ω := ∑ t ∈ range T, inner ℝ (v ω t) (amplify c γ (w ω t) - h (a t))
  let C := (T : ℝ) * (β / 2 * (D / γ)^2 * fwWeight i ^ 2)
  have hl : r.avg lin ≤ L * D * R / γ := stage_linear hp hw hγ hB hd a g hm.bound hh hi
  have hs (ω : Ω) : gap (i+1) ω ≤
      (1 - fwWeight i) * gap i ω + fwWeight i * lin ω + C :=
    cascade_gap (W := copies W seed ω) (N := N) (T := T)
      (fun j hj => (hw j hj).feasible (seed j ω)) hK hc hγ hd hb hm a h hi
  refine (r.avg_mono hs).trans ?_
  rw [Law.avg_add, Law.avg_add, Law.avg_mul, Law.avg_mul, Law.avg_const]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (fwWeight_pos i).le)) le_rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {G : ℝ≥0} {f : ℕ → E → ℝ}
local notation "d" => (Module.finrank ℝ E : ℝ)

/-- Theorem 12.4 in expectation, with the same radius and constants. -/
theorem boost_book_mean (hp : Independent P p seed N)
    (hw : ∀ i < N, IsWeakInMean (W i) (p i) K c H γ R T)
    (hK : Convex ℝ K) (hc : c ∈ K) (hcl : IsClosed K) (hγ : 0 < γ)
    (hG : 0 < G) (hD : 0 < D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (hf : ∀ t < T, ConvexOn ℝ Set.univ (f t)) (hl : ∀ t < T, LipschitzWith G (f t))
    (a : ℕ → A) (hN : 0 < N) (hh : h ∈ convexHull ℝ H) (hH : ∀ u ∈ H, ∀ x, u x ∈ K) :
    (∑ ω, P ω * ∑ t ∈ range T, (f t (boost μ (projection ⟨c,hc⟩ hcl hK)
      (copies W seed ω) a c γ D (D / (γ * Real.sqrt N)) G f N t) - f t (h (a t)))) ≤
      6 * d * G * D * T / (γ * Real.sqrt N) + 2 * G * D * R / γ := by
  let δ := D / (γ * Real.sqrt N)
  let proj := projection ⟨c,hc⟩ hcl hK
  have hproj : ∀ x, IsProjection K x (proj x) := projection_spec ⟨c,hc⟩ hcl hK
  have hδ : 0 < δ := by unfold δ; positivity
  let F' := fun t => extension μ proj G δ (f t)
  let x ω := cascade (copies W seed ω) a c γ (2 * G * D) (feedback μ proj G δ f) N
  let r : Law Ω := ⟨P, hp.nonneg, hp.total⟩
  let gap ω := ∑ t ∈ range T, (F' t (x ω t) - F' t (h (a t)))
  let actual ω := ∑ t ∈ range T, (f t (proj (x ω t)) - f t (h (a t)))
  have hcomp (ω : Ω) : actual ω ≤ gap ω + T * (2 * G * δ) := by
    have e : (T : ℝ) * (2 * G * δ) = ∑ _t ∈ range T, 2 * (G : ℝ) * δ := by
      rw [sum_const, card_range, nsmul_eq_mul]
    unfold actual gap
    rw [e, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have ht' := mem_range.mp ht
    have he := (abs_le.mp (extension_error_book μ hproj hδ (hl t ht')
      (hull_mem hK hH hh (a t)))).2
    unfold F'
    linarith only [he, projection_le_extension μ hproj hK hδ (hf t ht') (hl t ht') (x ω t)]
  have hs := smooth_regret_mean hp hw hK hc hγ (by positivity : 0 < 2 * (G : ℝ) * D)
    hd (by positivity) (extension_models μ hproj hK hδ hf hl) a hN hh
  change r.avg actual ≤ _
  refine (r.avg_mono hcomp).trans ?_
  rw [Law.avg_add, Law.avg_const]
  have hdim : 1 ≤ d := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hcost : 2 * G * δ ≤ 2 * d * G * δ := by
    linarith only [mul_le_mul_of_nonneg_right hdim (show 0 ≤ 2 * (G : ℝ) * δ by positivity)]
  refine (add_le_add hs (mul_le_mul_of_nonneg_left hcost
    (show (0 : ℝ) ≤ T by positivity))).trans_eq ?_
  unfold δ
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

end LeanOCO.Chapter12.Randomized
