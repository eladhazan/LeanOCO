module

public import LeanOCO.Basic
public import LeanOCO.Chapter04.LogDet
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Online Newton step and the log determinant

Theorem 4.5 in Hazan, *Introduction to Online Convex Optimization*, §4.4.
Lean indexes plays from zero. The matrix for the update after play `t` is
`A (t+1)`. The first application of Lemma 4.7 makes the leverage costs
telescope. A second application, at a scalar matrix of the same trace,
retains the dimension in the denominator of the logarithm.
-/

@[expose] public section

namespace LeanOCO.Chapter04

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ℕ → Matrix ι ι ℝ} {g : ℕ → ι → ℝ} {ε G : ℝ} {T : ℕ}

/-- The regularizer makes all matrix iterates positive definite. -/
theorem ons_posDef (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t))
    (t : ℕ) (ht : t ≤ T) : (A t).PosDef := by
  induction t with
  | zero =>
    rw [h0]
    exact PosDef.one.smul hε
  | succ t ih =>
    rw [hstep t ht]
    exact (ih (Nat.le_of_succ_le ht)).add_posSemidef (by
      simpa using posSemidef_vecMulVec_self_star (g t))

/-- The trace is the initial trace plus the sum of squared gradient norms. -/
theorem ons_trace (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    (A T).trace = ε * Fintype.card ι + ∑ t ∈ range T, g t ⬝ᵥ g t := by
  have he : (∑ t ∈ range T, g t ⬝ᵥ g t) = (A T).trace - (A 0).trace := by
    rw [← sum_range_sub (fun t => (A t).trace) T]
    apply sum_congr rfl
    intro t ht
    rw [hstep t (mem_range.mp ht), trace_add, trace_vecMulVec, add_sub_cancel_left]
  rw [he, h0, trace_smul, trace_one, smul_eq_mul, add_sub_cancel]

/-- For one rank-one update, the leverage cost is bounded by the change
in log determinant. -/
theorem ons_leverage_step {M N : Matrix ι ι ℝ} {v : ι → ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hstep : N = M + vecMulVec v v) :
    v ⬝ᵥ (N⁻¹ *ᵥ v) ≤ Real.log N.det - Real.log M.det := by
  have h := trace_sub_le_logdet hN hM
  have hd : N - M = vecMulVec v v := by rw [hstep, add_sub_cancel_left]
  rw [hd, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    Real.log_div hN.det_pos.ne' hM.det_pos.ne'] at h
  exact h

theorem ons_leverage_telescope (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      Real.log (A T).det - Real.log (A 0).det := by
  rw [← sum_range_sub (fun t => Real.log (A t).det) T]
  apply sum_le_sum
  intro t ht
  have h := mem_range.mp ht
  exact ons_leverage_step (ons_posDef hε h0 hstep t h.le)
    (ons_posDef hε h0 hstep (t+1) h) (hstep t h)

/-- Compare a positive definite matrix with a scalar matrix of at least
the same trace. This is the arithmetic-geometric mean inequality for
the eigenvalues, derived here from the log determinant inequality. -/
theorem logdet_le_scalar {M : Matrix ι ι ℝ} (hM : M.PosDef) {a : ℝ} (ha : 0 < a)
    (htr : M.trace ≤ a * Fintype.card ι) :
    Real.log M.det ≤ (Fintype.card ι : ℝ) * Real.log a := by
  have hI : (a • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul ha
  have hinv : (a • (1 : Matrix ι ι ℝ))⁻¹ = a⁻¹ • (1 : Matrix ι ι ℝ) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul,
      Matrix.one_mul]
  have h := trace_sub_le_logdet hI hM
  rw [Real.log_div hI.det_pos.ne' hM.det_pos.ne', hinv, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, smul_eq_mul, trace_sub, trace_smul, smul_eq_mul, trace_one, det_smul,
    det_one, mul_one, Real.log_pow] at h
  exact sub_nonneg.mp ((mul_nonneg (inv_nonneg.mpr ha.le) (sub_nonneg.mpr htr)).trans h)

variable [Nonempty ι]

/-- A bound using only the realized gradient energy. -/
theorem ons_leverage_sum_data (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t)) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      (Fintype.card ι : ℝ) * Real.log
        (1 + (∑ t ∈ range T, g t ⬝ᵥ g t) / ((Fintype.card ι : ℝ) * ε)) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n; positivity
  have hT := ons_posDef hε h0 hstep T le_rfl
  have ha : 0 < (A T).trace / n := div_pos hT.trace_pos hn
  have hdet := logdet_le_scalar hT ha (div_mul_cancel₀ (A T).trace hn.ne').symm.le
  refine (ons_leverage_telescope hε h0 hstep).trans ((sub_le_sub_right hdet _).trans ?_)
  · rw [h0, det_smul, det_one, mul_one, Real.log_pow, ← mul_sub,
      ← Real.log_div ha.ne' hε.ne', ons_trace h0 hstep]
    have he (s : ℝ) : (ε * n + s) / n / ε = 1 + s / (n * ε) := by
      field_simp
    exact le_of_eq (congrArg (fun z => n * Real.log z) (he _))

/-- The sharper uniform bound obtained by averaging over the dimension. -/
theorem ons_leverage_sum_sharp (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t))
    (hg : ∀ t < T, g t ⬝ᵥ g t ≤ G ^ 2) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + T * G ^ 2 / ((Fintype.card ι : ℝ) * ε)) := by
  have hsum : ∑ t ∈ range T, g t ⬝ᵥ g t ≤ T * G ^ 2 := by
    simpa using sum_le_sum (s := range T) (fun t ht => hg t (mem_range.mp ht))
  have hs : 0 ≤ ∑ t ∈ range T, g t ⬝ᵥ g t := by
    exact sum_nonneg fun t _ => sum_nonneg fun i _ => mul_self_nonneg _
  refine (ons_leverage_sum_data hε h0 hstep).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right hsum (by positivity)))) (by positivity)

/-- The leverage sum in the proof of Theorem 4.5. -/
theorem ons_leverage_sum (hε : 0 < ε) (h0 : A 0 = ε • (1 : Matrix ι ι ℝ))
    (hstep : ∀ t < T, A (t+1) = A t + vecMulVec (g t) (g t))
    (hg : ∀ t < T, g t ⬝ᵥ g t ≤ G ^ 2) :
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t+1))⁻¹ *ᵥ g t) ≤
      (Fintype.card ι : ℝ) * Real.log (1 + T * G ^ 2 / ε) := by
  have hn : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  refine (ons_leverage_sum_sharp hε h0 hstep hg).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.log_le_log (by positivity)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hε (le_mul_of_one_le_left hε.le hn))

end LeanOCO.Chapter04
