module

public import LeanOCO.Basic
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Projection in a positive semidefinite quadratic form

The weighted projection used in Algorithms 12 and 19 may have multiple
minimizers when the matrix is singular. The potential inequality holds for
every minimizer. Solving H v = g avoids choosing an inverse on the null space.
-/

@[expose] public section

namespace LeanOCO

open Matrix Filter Topology

variable {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
variable {K : Set (ι → ℝ)} {x y u g v : ι → ℝ}

/-- Squared matrix seminorm. -/
noncomputable def energy (H : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ (H *ᵥ v)

/-- Exact constrained minimization, allowing arbitrary ties. -/
structure IsWeightedProjection (K : Set (ι → ℝ)) (H : Matrix ι ι ℝ)
    (y x : ι → ℝ) : Prop where
  mem : x ∈ K
  minimizes : ∀ u ∈ K, energy H (y - x) ≤ energy H (y - u)

theorem energy_nonneg (hh : H.PosSemidef) (v : ι → ℝ) : 0 ≤ energy H v := by
  simpa [energy] using hh.dotProduct_mulVec_nonneg v

theorem weighted_symm (hh : H.PosSemidef) (v w : ι → ℝ) :
    v ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ (H *ᵥ v) := by
  have he : Hᵀ = H := by simpa using hh.isHermitian.eq
  rw [dotProduct_mulVec, ← mulVec_transpose, he, dotProduct_comm]

theorem energy_sub_smul (hh : H.PosSemidef) (x v : ι → ℝ) (a : ℝ) :
    energy H (x - a • v) =
      energy H x - 2 * a * (x ⬝ᵥ (H *ᵥ v)) + a^2 * energy H v := by
  simp only [energy, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [weighted_symm hh v x]
  ring

/-- A minimizer exists on nonempty compact K even for a singular form. -/
theorem exists_weightedProjection (hc : IsCompact K) (hne : K.Nonempty)
    (H : Matrix ι ι ℝ) (y : ι → ℝ) : ∃ x, IsWeightedProjection K H y x := by
  have hct : Continuous (fun x => energy H (y - x)) := by
    simp only [energy, mulVec, dotProduct, Pi.sub_apply]
    fun_prop
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn hne hct.continuousOn
  exact ⟨x, hx, fun _ hu => hm hu⟩

/-- The first variation along any feasible chord is nonnegative. -/
theorem IsWeightedProjection.stationary (hp : IsWeightedProjection K H y x)
    (hK : Convex ℝ K) (hh : H.PosSemidef) (hu : u ∈ K) :
    (y - x) ⬝ᵥ (H *ᵥ (u - x)) ≤ 0 := by
  have hlim : Tendsto (fun t : ℝ => t * energy H (u - x)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.mul_const (energy H (u - x))
  suffices 2 * ((y - x) ⬝ᵥ (H *ᵥ (u - x))) ≤ 0 by linarith
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hmem : x + t • (u - x) ∈ K := by
    rw [show x + t • (u - x) = (1 - t) • x + t • u by
      rw [smul_sub, sub_smul, one_smul]
      abel]
    exact hK hp.mem hu (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
  have he := hp.minimizes _ hmem
  rw [← sub_sub, energy_sub_smul hh] at he
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [he]

theorem IsWeightedProjection.pythagorean (hp : IsWeightedProjection K H y x)
    (hK : Convex ℝ K) (hh : H.PosSemidef) (hu : u ∈ K) :
    energy H (y - x) + energy H (x - u) ≤ energy H (y - u) := by
  have he := energy_sub_smul hh (y - x) (u - x) 1
  rw [one_smul, sub_sub_sub_cancel_right] at he
  have hn : energy H (x - u) = energy H (u - x) := by
    rw [← neg_sub u x]
    rw [energy, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, energy]
  linarith only [hp.stationary hK hh hu, he, hn]

/-- Shared one-step inequality for online Newton step and AdaGrad. -/
theorem IsWeightedProjection.step (hh : H.PosSemidef) (hK : Convex ℝ K)
    (hu : u ∈ K) (hv : H *ᵥ v = g) {η : ℝ} {z : ι → ℝ}
    (hp : IsWeightedProjection K H (x - η • v) z) :
    2 * η * (g ⬝ᵥ (x - u)) ≤
      energy H (x - u) - energy H (z - u) + η^2 * (g ⬝ᵥ v) := by
  have he := (le_add_of_nonneg_left (energy_nonneg hh _)).trans (hp.pythagorean hK hh hu)
  rw [sub_right_comm, energy_sub_smul hh, hv, dotProduct_comm _ g,
      show energy H v = g ⬝ᵥ v by rw [energy, hv, dotProduct_comm]] at he
  linarith only [he]

end LeanOCO
