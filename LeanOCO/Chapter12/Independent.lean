module

public import LeanOCO.Chapter12.Weak
public import LeanOCO.Chapter09.Generalization

/-!
# Fresh random seeds in the boosting cascade

Section 12.2.2. A seed specifies a weak learner's entire random tape. For fixed
contexts and losses, the feedback stream at stage i depends only on earlier
seeds. We may therefore average the fixed-stream guarantee over seed i.
-/

@[expose] public section

namespace LeanOCO.Chapter12.Randomized

open Finset LeanOCO.Chapter07 LeanOCO.Chapter09
open scoped Classical

variable {Ω S : Type*} [Fintype Ω] [Fintype S] {P : Ω → ℝ} {p : ℕ → S → ℝ}
variable {seed : ℕ → Ω → S} {N T : ℕ}

/-- Independence in expectation form. A test selected using only the preceding
seeds has the same expectation after replacing seed i with a fresh draw. -/
structure Independent (P : Ω → ℝ) (p : ℕ → S → ℝ) (seed : ℕ → Ω → S) (N : ℕ) : Prop where
  nonneg : ∀ ω, 0 ≤ P ω
  total : ∑ ω, P ω = 1
  pos : ∀ i < N, ∀ s, 0 ≤ p i s
  mass : ∀ i < N, ∑ s, p i s = 1
  fresh : ∀ i < N, ∀ Q : Ω → S → ℝ,
    (∀ ω ω', (∀ j < i, seed j ω = seed j ω') → Q ω = Q ω') →
    (∑ ω, P ω * Q ω (seed i ω)) = ∑ ω, P ω * ∑ s, p i s * Q ω s

/-- Read the tape for a given stage from a sample of N independent tapes.
The fallback is never read in the first N stages. -/
def tape (z : S) (i : ℕ) (ω : Fin N → S) : S :=
  if hi : i < N then ω ⟨i, hi⟩ else z

/-- The product law of Chapter 9 satisfies the independence condition. -/
theorem iid_independent (q : Law S) (z : S) (N : ℕ) :
    Independent (iid q N).mass (fun _ => q.mass) (tape z) N := by
  refine ⟨(iid q N).nonneg, (iid q N).total, fun _ _ => q.nonneg, fun _ _ => q.total, ?_⟩
  intro i hi Q hQ
  let t : Fin N := ⟨i, hi⟩
  change (iid q N).avg (fun ω => Q ω (tape z i ω)) =
    (iid q N).avg (fun ω => q.avg (Q ω))
  rw [← iid_refresh q t (fun ω => Q ω (tape z i ω))]
  apply congrArg (iid q N).avg
  funext ω
  apply congrArg q.avg
  funext s
  have he : Q (Function.update ω t s) = Q ω := by
    apply hQ
    intro j hj
    have hj' := hj.trans hi
    have hne : (⟨j, hj'⟩ : Fin N) ≠ t := fun e => hj.ne (congrArg Fin.val e)
    simp only [tape, dif_pos hj', Function.update_of_ne hne]
  simp only [he, tape, dif_pos hi, t, Function.update_self]

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : ℕ → S → Learner A E} {K : Set E} {c : E}
variable {γ D L R : ℝ} {H : Set (A → E)} {h : A → E}

/-- Definition 12.1 in expectation for each fixed sequence.
The quantifier over sequences is outside the expectation. -/
structure IsWeakInMean (V : S → Learner A E) (q : S → ℝ)
    (K : Set E) (c : E) (H : Set (A → E)) (γ R : ℝ) (T : ℕ) : Prop where
  feasible : ∀ s a g, ∀ t < T, response (V s) a g t ∈ K
  compete : ∀ a g, (∀ t < T, ∀ x ∈ K, ∀ y ∈ K, inner ℝ (g t) (x-y) ≤ 1) →
    ∀ h ∈ H, (∑ s, q s * ∑ t ∈ range T, inner ℝ (g t) (response (V s) a g t)) ≤
      γ * (∑ t ∈ range T, inner ℝ (g t) (h (a t))) +
        (1 - γ) * (∑ t ∈ range T, inner ℝ (g t) c) + R

private theorem scaled {V : S → Learner A E} (q : Law S)
    (hw : IsWeakInMean V q.mass K c H γ R T)
    (hγ : 0 < γ) (hB : 0 < L * D)
    (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) (a : ℕ → A) (g : ℕ → E)
    (hg : ∀ t < T, ‖g t‖ ≤ L) (hh : h ∈ convexHull ℝ H) :
    q.avg (fun s => ∑ t ∈ range T, inner ℝ (g t)
      (amplify c γ (response (V s) a (normalize (L*D) g) t) - h (a t))) ≤ L * D * R / γ := by
  let w s := response (V s) a (normalize (L*D) g)
  let score (u : A → E) := ∑ t ∈ range T, inner ℝ (g t) (u (a t))
  let C := L * D * R / γ
  let z := q.avg (fun s => ∑ t ∈ range T, inner ℝ (g t) (amplify c γ (w s t)))
  let U := {u : A → E | z ≤ score u + C}
  have hsub : H ⊆ U := by
    intro u hu
    have hcomp := hw.compete a _ (normalized_range hB hd hg) u hu
    change q.avg (fun s => ∑ t ∈ range T,
      inner ℝ (normalize (L*D) g t) (w s t)) ≤ _ at hcomp
    simp only [normalize, real_inner_smul_left, ← mul_sum, Law.avg_mul] at hcomp
    have hs := mul_le_mul_of_nonneg_left hcomp hB.le
    rw [mul_inv_cancel_left₀ hB.ne', mul_add, mul_add, mul_left_comm (L*D) γ,
      mul_inv_cancel_left₀ hB.ne', mul_left_comm (L*D) (1-γ), mul_inv_cancel_left₀ hB.ne'] at hs
    change z ≤ score u + C
    simp only [z, score, C, amplify, inner_sub_right, inner_add_right, real_inner_smul_right,
      sum_sub_distrib, sum_add_distrib, ← mul_sum, Law.avg_add, Law.avg_const, Law.avg_mul,
      Law.avg_sub]
    field_simp
    linarith only [hs]
  have hv : Convex ℝ U := by
    intro u hu v hv b d hb hd' hbd
    change z ≤ score (b • u + d • v) + C
    change z ≤ score u + C at hu
    change z ≤ score v + C at hv
    have he : score (b • u + d • v) = b * score u + d * score v := by
      simp only [score, Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right,
        sum_add_distrib, mul_sum]
    rw [he]
    calc
      z = b * z + d * z := by rw [← add_mul, hbd, one_mul]
      _ ≤ b * (score u + C) + d * (score v + C) :=
        add_le_add (mul_le_mul_of_nonneg_left hu hb) (mul_le_mul_of_nonneg_left hv hd')
      _ = _ := by linear_combination C * hbd
  have hf : z ≤ score h + C := convexHull_min hsub hv hh
  simp only [inner_sub_right, sum_sub_distrib, Law.avg_sub, Law.avg_const]
  exact sub_le_iff_le_add.mpr (hf.trans_eq (add_comm _ _))

def copies (W : ℕ → S → Learner A E) (seed : ℕ → Ω → S) (ω : Ω) (i : ℕ) : Learner A E :=
  W i (seed i ω)

omit [Fintype Ω] [Fintype S] in
theorem cascade_prefix (W : ℕ → S → Learner A E) (seed : ℕ → Ω → S)
    (a : ℕ → A) (c : E) (γ B : ℝ) (g : ℕ → E → E)
    (i : ℕ) (ω ω' : Ω) (he : ∀ j < i, seed j ω = seed j ω') :
    cascade (copies W seed ω) a c γ B g i = cascade (copies W seed ω') a c γ B g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hw : copies W seed ω i = copies W seed ω' i := congrArg (W i) (he i (Nat.lt_succ_self i))
    simp only [cascade, hw, ih (fun j hj => he j (Nat.lt_succ_of_lt hj))]

/-- The full linear feedback for copy i is selected by earlier copies. -/
theorem stage_linear (hp : Independent P p seed N)
    (hw : ∀ i < N, IsWeakInMean (W i) (p i) K c H γ R T)
    (hγ : 0 < γ) (hB : 0 < L*D) (hd : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D)
    (a : ℕ → A) (g : ℕ → E → E) (hg : ∀ t < T, ∀ x, ‖g t x‖ ≤ L)
    (hh : h ∈ convexHull ℝ H) {i : ℕ} (hi : i < N) :
    let v := fun ω t => g t (cascade (copies W seed ω) a c γ (L*D) g i t)
    (∑ ω, P ω * ∑ t ∈ range T, inner ℝ (v ω t)
      (amplify c γ (response (copies W seed ω i) a (normalize (L*D) (v ω)) t) - h (a t)))
      ≤ L * D * R / γ := by
  let v := fun ω t => g t (cascade (copies W seed ω) a c γ (L*D) g i t)
  let Q := fun ω s => ∑ t ∈ range T, inner ℝ (v ω t)
    (amplify c γ (response (W i s) a (normalize (L*D) (v ω)) t) - h (a t))
  have hQ : ∀ ω ω', (∀ j < i, seed j ω = seed j ω') → Q ω = Q ω' := by
    intro ω ω' he
    simp only [Q, v, cascade_prefix W seed a c γ (L*D) g i ω ω' he]
  change (∑ ω, P ω * Q ω (seed i ω)) ≤ _
  rw [hp.fresh i hi Q hQ]
  let q : Law S := ⟨p i, hp.pos i hi, hp.mass i hi⟩
  let r : Law Ω := ⟨P, hp.nonneg, hp.total⟩
  exact (r.avg_mono (f := fun ω => q.avg (Q ω)) (g := fun _ => L * D * R / γ)
    (fun ω => scaled q (hw i hi) hγ hB hd a (v ω) (fun t ht => hg t ht _) hh)).trans_eq
      (r.avg_const _)

end LeanOCO.Chapter12.Randomized
