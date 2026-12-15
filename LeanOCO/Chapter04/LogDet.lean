module

public import LeanOCO.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The log determinant inequality

Hazan, *Introduction to Online Convex Optimization*, Lemma 4.7. The
spectral proof works for arbitrary positive definite A and B. It does
not require that A dominates B in the positive semidefinite order.
-/

@[expose] public section

namespace LeanOCO.Chapter04

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

/-- Factor a positive definite real matrix by taking square roots of its
eigenvalues. The factor need not itself be symmetric. -/
theorem exists_mul_conjTranspose (ha : A.PosDef) :
    ∃ C : Matrix ι ι ℝ, A = C * Cᴴ := by
  let d : ι → ℝ := fun i => Real.sqrt (ha.1.eigenvalues i)
  have he : diagonal d * (diagonal d)ᴴ = diagonal (RCLike.ofReal ∘ ha.1.eigenvalues : ι → ℝ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    change d i * d i = ha.1.eigenvalues i
    exact Real.mul_self_sqrt (ha.eigenvalues_pos i).le
  refine ⟨(ha.1.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal d, ha.1.spectral_theorem.trans ?_⟩
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, ← he, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Summing log x ≤ x − 1 over the eigenvalues gives the tangent
inequality at the identity. -/
theorem logdet_le_trace_sub_card (ha : A.PosDef) :
    Real.log A.det ≤ A.trace - Fintype.card ι := by
  have hd : A.det = ∏ i, ha.1.eigenvalues i := ha.1.det_eq_prod_eigenvalues
  have ht : A.trace = ∑ i, ha.1.eigenvalues i := ha.1.trace_eq_sum_eigenvalues
  rw [hd, ht, Real.log_prod (fun i _ => (ha.eigenvalues_pos i).ne')]
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] using
    sum_le_sum (s := univ) (fun i _ => Real.log_le_sub_one_of_pos (ha.eigenvalues_pos i))

/-- Lemma 4.7. Write A⁻¹ = C Cᵀ and apply the scalar spectral bound
to Cᵀ B C, whose trace equals that of A⁻¹ B. -/
theorem trace_sub_le_logdet (ha : A.PosDef) (hb : B.PosDef) :
    Matrix.trace (A⁻¹ * (A - B)) ≤ Real.log (A.det / B.det) := by
  obtain ⟨C, hc⟩ := exists_mul_conjTranspose ha.inv
  have hdet : C.det * Cᴴ.det = A.det⁻¹ := by
    rw [← det_mul, ← hc, det_nonsing_inv, Ring.inverse_eq_inv]
  have hcn : C.det ≠ 0 := left_ne_zero_of_mul (hdet.trans_ne (inv_ne_zero ha.det_pos.ne'))
  have hp := hb.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hcn)
  have hd : (Cᴴ * B * C).det = (A.det / B.det)⁻¹ := by
    rw [det_mul, det_mul, div_eq_mul_inv, mul_inv, inv_inv, ← hdet]
    ring
  have ht := logdet_le_trace_sub_card hp
  rw [hd, Real.log_inv, trace_mul_cycle, ← hc] at ht
  rw [Matrix.mul_sub, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
    trace_sub, trace_one]
  linarith only [ht]

end LeanOCO.Chapter04
