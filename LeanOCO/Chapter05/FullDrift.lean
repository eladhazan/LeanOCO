module

public import LeanOCO.Chapter04.WeightedProjection
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Order

/-!
# AdaGrad with a full matrix: variation of the metric

Hazan, *Introduction to Online Convex Optimization*, §5.6, Lemma 5.15.
A rank-one update of the squared metric increases the metric itself in
the positive semidefinite order. The proof uses the eigenvectors of the
difference of the square roots. The roots can be singular and need not
commute.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Matrix Finset
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {d g : ι → ℝ} {D : ℝ}

/-- The full AdaGrad metric exists even for a singular Gram matrix. -/
theorem exists_psd_sqrt (ha : A.PosSemidef) :
    ∃ S : Matrix ι ι ℝ, S.PosSemidef ∧ S * S = A := by
  classical
  exact ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).posSemidef, CFC.sqrt_mul_sqrt_self _ ha.nonneg⟩

private theorem energy_square (ha : A.PosSemidef) (v : ι → ℝ) :
    energy (A * A) v = (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  have he : Aᵀ = A := ha.isHermitian.isSymm
  rw [energy, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, he]

/-- Monotonicity of the positive semidefinite square root. If `B - A`
had a negative eigenvalue with eigenvector v, then `‖A v‖² > ‖B v‖²`,
contrary to the order of the squares. -/
theorem psd_sqrt_mono (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : (B * B - A * A).PosSemidef) : (B - A).PosSemidef := by
  classical
  have h := hb.isHermitian.sub ha.isHermitian
  apply h.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let v : ι → ℝ := (h.eigenvectorBasis i).ofLp
  let r := h.eigenvalues i
  change 0 ≤ r
  by_contra! hr
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).not.mpr (h.eigenvectorBasis.orthonormal.ne_zero i)
  have hvv : 0 < v ⬝ᵥ v := by simpa using dotProduct_star_self_pos_iff.mpr hv
  have he : B *ᵥ v - A *ᵥ v = r • v := by
    rw [← sub_mulVec]
    exact h.mulVec_eigenvectorBasis i
  have hav : A *ᵥ v = B *ᵥ v - r • v := by rw [← he, sub_sub_cancel]
  have hle : energy (A * A) v ≤ energy (B * B) v := by
    simpa only [energy, sub_mulVec, dotProduct_sub, sub_nonneg] using energy_nonneg hs v
  rw [energy_square ha, energy_square hb, hav] at hle
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (B *ᵥ v) v] at hle
  have hpos : 0 < r ^ 2 * (v ⬝ᵥ v) := mul_pos (sq_pos_of_ne_zero hr.ne) hvv
  have hneg : r * (v ⬝ᵥ (B *ᵥ v)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr.le (energy_nonneg hb v)
  linarith only [hle, hneg, hpos]

/-- Bound a positive semidefinite quadratic form by the trace times
the Euclidean norm squared, using Cauchy–Schwarz on the rows of its root. -/
theorem energy_le_trace (ha : A.PosSemidef) (d : ι → ℝ) :
    energy A d ≤ (d ⬝ᵥ d) * A.trace := by
  obtain ⟨S, hS, rfl⟩ := exists_psd_sqrt ha
  have hsymm : Sᵀ = S := hS.isHermitian.isSymm
  rw [energy_square hS, Matrix.trace, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (S i ⬝ᵥ d) * (S i ⬝ᵥ d) ≤ (d ⬝ᵥ d) * (S * S) i i
  rw [← sq, dotProduct_comm (S i), Matrix.mul_apply]
  have hentry (j : ι) : S j i = S i j := congrArg (fun M => M i j) hsymm
  simpa only [dotProduct, hentry, sq] using sum_mul_sq_le_sq_mul_sq univ d (S i)

/-- The single-round estimate behind the full-matrix part of Lemma 5.15. -/
theorem full_drift (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : B * B = A * A + vecMulVec g g) (hd : d ⬝ᵥ d ≤ D ^ 2) :
    energy B d - energy A d ≤ D ^ 2 * (B.trace - A.trace) := by
  have h : (B - A).PosSemidef := psd_sqrt_mono ha hb (by
    rw [hs, add_sub_cancel_left]
    simpa using posSemidef_vecMulVec_self_star g)
  have he := (energy_le_trace h d).trans (mul_le_mul_of_nonneg_right hd h.trace_nonneg)
  simpa only [energy, sub_mulVec, dotProduct_sub, trace_sub] using he

/-- Lemma 5.15. Summing the metric increments telescopes their traces.
The displacement may be different at each time. -/
theorem full_drift_sum {H : ℕ → Matrix ι ι ℝ} {x g : ℕ → ι → ℝ} {u : ι → ℝ} {T : ℕ}
    (h0 : H 0 = 0) (hh : ∀ t ≤ T, (H t).PosSemidef)
    (hs : ∀ t < T, H (t+1) * H (t+1) = H t * H t + vecMulVec (g t) (g t))
    (hd : ∀ t < T, (x t - u) ⬝ᵥ (x t - u) ≤ D ^ 2) :
    ∑ t ∈ range T, (energy (H (t+1)) (x t - u) - energy (H t) (x t - u)) ≤
      D ^ 2 * (H T).trace := by
  have hstep (t : ℕ) (ht : t < T) := full_drift (hh _ ht.le) (hh (t+1) ht) (hs t ht) (hd t ht)
  refine (sum_le_sum (s := range T) fun t ht => hstep t (mem_range.mp ht)).trans_eq ?_
  rw [← mul_sum, sum_range_sub (fun t => (H t).trace), h0, trace_zero, sub_zero]

end LeanOCO.Chapter05
