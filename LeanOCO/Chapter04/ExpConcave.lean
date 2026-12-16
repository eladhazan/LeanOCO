module

public import LeanOCO.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Mul

/-!
# Exp-concavity and curvature along the gradient

Definition 4.1 and Lemmas 4.2–4.3 of Hazan, *Introduction to Online Convex
Optimization*, §4.2 (arXiv:1909.05207v3). The lower bound holds both for a supporting
subgradient on the domain and for a derivative along a comparison chord.
-/

@[expose] public section

namespace LeanOCO.Chapter04

/-- Scalar logarithm estimate in Lemma 4.3. The upper endpoint is open
because the argument of the logarithm must be positive. -/
theorem log_one_sub_quadratic {z : ℝ} (hl : -1 ≤ z) (hu : z < 1) :
    Real.log (1 - z) ≤ -z - z ^ 2 / 4 := by
  let F : ℝ → ℝ := fun t => Real.log (1 - t * z) + t * z + (t * z) ^ 2 / 4
  let F' : ℝ → ℝ := fun t => -(t * z ^ 2 * (1 + t * z)) / (2 * (1 - t * z))
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < 1 - t * z := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · simp [← h]
    exact sub_pos.mpr ((mul_lt_mul_of_pos_left hu h).trans_le (by simpa using ht.2))
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt F (F' t) t := by
    have h := (hasDerivAt_id' t).mul_const z
    have he := ((((h.const_sub 1).log (hm t ht).ne').add h).add ((h.pow 2).div_const 4))
    convert he using 1
    unfold F'
    have hpos := hm t ht
    field_simp
    ring
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
  have hc' : 0 ≤ 1 + c * z := by
    linarith only [hc.2, mul_le_mul_of_nonneg_left hl hc.1.le]
  have hn : F' c ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg hc.1.le (sq_nonneg z)) hc'))
      (mul_nonneg (by norm_num) (hm _ (Set.Ioo_subset_Icc_self hc)).le)
  rw [he] at hn
  simp [F] at hn
  linarith only [hn]

variable {ι : Type*} [Fintype ι]

/-- Definition 4.1. The exponential transform is concave on the feasible set. -/
def ExpConcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : Set E) (α : ℝ) (f : E → ℝ) : Prop :=
  ConcaveOn ℝ K (fun z => Real.exp (-α * f z))

variable {K : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {x y g : ι → ℝ} {α γ G D : ℝ}

/-- The tangent bound to the exponential transform along the comparison chord. -/
theorem ExpConcaveOn.tangent (hc : ExpConcaveOn K α f) (hy : y ∈ K) (hx : x ∈ K)
    (hd : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (g ⬝ᵥ (x - y)) 0) :
    Real.exp (α * (f y - f x)) ≤ 1 - α * (g ⬝ᵥ (x - y)) := by
  unfold ExpConcaveOn at hc
  have hc' := hc.comp_affineMap (AffineMap.lineMap y x)
  have ht : HasDerivAt ((fun z => Real.exp (-α * f z)) ∘ (AffineMap.lineMap y x : ℝ →ᵃ[ℝ] _))
      (Real.exp (-α * f y) * (-α * (g ⬝ᵥ (x - y)))) 0 := by
    simpa [Function.comp_def, AffineMap.lineMap_apply_module', add_comm] using (hd.const_mul (-α)).exp
  have hs := hc'.slope_le_of_hasDerivAt (by simpa using hy) (by simpa using hx) zero_lt_one ht
  simp [slope] at hs
  rw [show α * (f y - f x) = -α * f x - -α * f y by ring, Real.exp_sub]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  simp only [dotProduct_sub, neg_mul]
  linarith only [hs]

open Filter Topology

/-- A supporting subgradient of the loss gives a supporting plane from above
for its exponential transform. This includes nonsmooth boundary points. -/
theorem ExpConcaveOn.tangent_of_subgradient (hc : ExpConcaveOn K α f)
    (hy : y ∈ K) (hx : x ∈ K) (ha : 0 < α)
    (hs : ∀ z ∈ K, f y + g ⬝ᵥ (z - y) ≤ f z) :
    Real.exp (α * (f y - f x)) ≤ 1 - α * (g ⬝ᵥ (x - y)) := by
  let w := Real.exp (α * (f y - f x))
  let q := α * (g ⬝ᵥ (x - y))
  have hw : 0 < w := Real.exp_pos _
  -- The chord lies below the exponential of the supporting affine function.
  have chord (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      (1 - t) + t * w ≤ Real.exp (-(t * q)) := by
    have hz := hc.1 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hlo := hc.2 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hsup := hs _ hz
    rw [show (1 - t) • y + t • x - y = t • (x - y) by
      rw [sub_smul, one_smul, smul_sub]
      abel, dotProduct_smul, smul_eq_mul] at hsup
    simp only [smul_eq_mul] at hlo
    have he : Real.exp (-α * f y) * w = Real.exp (-α * f x) := by
      unfold w
      rw [← Real.exp_add]
      congr 1
      ring
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-α * f y))
    rw [mul_add, mul_left_comm _ t w, he, mul_comm _ (1 - t), ← Real.exp_add]
    refine hlo.trans (Real.exp_le_exp.mpr ?_)
    unfold q
    linarith only [mul_le_mul_of_nonneg_left hsup ha.le]
  -- Compare slopes at zero using 1 + tq ≤ exp (tq).
  have hlim : Tendsto (fun t : ℝ => t * ((1 - w) * q)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h.mul_const ((1 - w) * q)
  change w ≤ 1 - q
  suffices w - 1 + q ≤ 0 by linarith only [this]
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hnon : 0 ≤ (1 - t) + t * w :=
    add_nonneg (sub_nonneg.mpr ht.2.le) (mul_nonneg ht.1.le hw.le)
  have hprod : ((1 - t) + t * w) * (t * q + 1) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t * q)) hnon).trans ?_
    refine (mul_le_mul_of_nonneg_right (chord t ht) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [hprod]

/-- A derivative along a feasible chord supplies the supporting inequality. -/
theorem ExpConcaveOn.support_of_deriv (hc : ExpConcaveOn K α f)
    (hy : y ∈ K) (hx : x ∈ K) (ha : 0 < α)
    (hd : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (g ⬝ᵥ (x - y)) 0) :
    f y + g ⬝ᵥ (x - y) ≤ f x := by
  have h := (Real.add_one_le_exp _).trans (hc.tangent hy hx hd)
  apply le_of_mul_le_mul_left _ ha
  linarith only [h]

/-- Rescale the exponential bound to 2γ and apply the logarithm estimate. -/
private theorem lower_of_tangent
    (htan : Real.exp (α * (f y - f x)) ≤ 1 - α * (g ⬝ᵥ (x - y)))
    (hb : |g ⬝ᵥ (x - y)| ≤ G * D) (hγ : 0 < γ) (ha : 2 * γ ≤ α)
    (hscale : 2 * γ * (G * D) ≤ 1) :
    f y - f x ≤ g ⬝ᵥ (y - x) - γ / 2 * (g ⬝ᵥ (y - x)) ^ 2 := by
  have hp : 0 < 2 * γ := by positivity
  have hα := hp.trans_le ha
  let r := 2 * γ / α
  have hr : 0 ≤ r := div_nonneg hp.le hα.le
  have hr' : r ≤ 1 := (div_le_one hα).mpr ha
  have he : Real.exp (2 * γ * (f y - f x)) ≤ 1 - 2 * γ * (g ⬝ᵥ (x - y)) := by
    have hv := convexOn_exp.2 (Set.mem_univ (α * (f y - f x))) (Set.mem_univ 0)
      hr (sub_nonneg.mpr hr') (by ring)
    rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, ← mul_assoc,
      show r * α = 2 * γ from div_mul_cancel₀ _ hα.ne', smul_eq_mul, smul_eq_mul,
      Real.exp_zero, mul_one] at hv
    refine hv.trans ((add_le_add (mul_le_mul_of_nonneg_left htan hr) le_rfl).trans_eq ?_)
    unfold r
    field_simp
    ring
  have hl : -1 ≤ 2 * γ * (g ⬝ᵥ (x - y)) := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hp.le, hscale]
  have hu := sub_pos.mp ((Real.exp_pos _).trans_le he)
  have hlog := (Real.log_le_log (Real.exp_pos _) he).trans (log_one_sub_quadratic hl hu)
  rw [Real.log_exp] at hlog
  rw [← neg_sub x y, dotProduct_neg]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hlog]

/-- Lemma 4.3 for any chosen subgradient on the feasible set. -/
theorem expConcave_lower_of_subgradient (hc : ExpConcaveOn K α f) (hy : y ∈ K) (hx : x ∈ K)
    (hs : ∀ z ∈ K, f y + g ⬝ᵥ (z - y) ≤ f z)
    (hb : |g ⬝ᵥ (x - y)| ≤ G * D) (hγ : 0 < γ) (ha : 2 * γ ≤ α)
    (hscale : 2 * γ * (G * D) ≤ 1) :
    f y - f x ≤ g ⬝ᵥ (y - x) - γ / 2 * (g ⬝ᵥ (y - x)) ^ 2 :=
  lower_of_tangent (hc.tangent_of_subgradient hy hx
    (lt_of_lt_of_le (by positivity : 0 < 2 * γ) ha) hs) hb hγ ha hscale

/-- Lemma 4.3 when only the derivative toward the comparator is known. -/
theorem expConcave_lower (hc : ExpConcaveOn K α f) (hy : y ∈ K) (hx : x ∈ K)
    (hd : HasDerivAt (fun t : ℝ => f (y + t • (x - y))) (g ⬝ᵥ (x - y)) 0)
    (hb : |g ⬝ᵥ (x - y)| ≤ G * D) (hγ : 0 < γ) (ha : 2 * γ ≤ α)
    (hscale : 2 * γ * (G * D) ≤ 1) :
    f y - f x ≤ g ⬝ᵥ (y - x) - γ / 2 * (g ⬝ᵥ (y - x)) ^ 2 :=
  lower_of_tangent (hc.tangent hy hx hd) hb hγ ha hscale

/-- On an open interval the sign of the second derivative of the transformed
function is exactly the required scalar curvature condition. -/
private theorem exp_concave_line_iff {S : Set ℝ} {a b c : ℝ → ℝ}
    (hS : Convex ℝ S) (ho : IsOpen S) (hα : 0 < α)
    (ha : ∀ t ∈ S, HasDerivAt a (b t) t) (hb : ∀ t ∈ S, HasDerivAt b (c t) t) :
    ConcaveOn ℝ S (fun t => Real.exp (-α * a t)) ↔ ∀ t ∈ S, α * b t ^ 2 ≤ c t := by
  let F := fun t => Real.exp (-α * a t)
  let F' := fun t => F t * (-α * b t)
  let F'' := fun t => F t * α * (α * b t ^ 2 - c t)
  have hd (t : ℝ) (ht : t ∈ S) : HasDerivAt F (F' t) t :=
    ((ha t ht).const_mul (-α)).exp
  have hd' (t : ℝ) (ht : t ∈ S) : HasDerivAt F' (F'' t) t := by
    convert (hd t ht).fun_mul ((hb t ht).const_mul (-α)) using 1
    unfold F'' F'
    ring
  have hsign (t : ℝ) : F'' t ≤ 0 ↔ α * b t ^ 2 ≤ c t := by
    have hp : 0 < F t * α := mul_pos (Real.exp_pos _) hα
    rw [show F'' t = F t * α * (α * b t ^ 2 - c t) from rfl, ← mul_zero (F t * α),
      mul_le_mul_iff_right₀ hp, sub_nonpos]
  constructor
  · intro hc t ht
    have hm : AntitoneOn (deriv F) S :=
      hc.antitoneOn_deriv (fun u hu => (hd u hu).differentiableAt)
    have hm' : AntitoneOn F' S := by
      intro u hu v hv huv
      rw [← (hd u hu).deriv, ← (hd v hv).deriv]
      exact hm hu hv huv
    apply (hsign t).mp
    rw [← (hd' t ht).deriv, ← derivWithin_of_isOpen ho ht]
    exact hm'.derivWithin_nonpos
  · intro h
    exact concaveOn_of_hasDerivWithinAt2_nonpos hS
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hd' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hsign t).mpr (h t (interior_subset ht)))

open scoped Matrix

/-- Lemma 4.2 as an equivalence on an open convex domain. The assumptions
describe the first and second derivatives along each line. The Hessian
inequality is stated through its quadratic form in every direction. -/
theorem expConcave_iff_hessian {grad : (ι → ℝ) → ι → ℝ}
    {H : (ι → ℝ) → Matrix ι ι ℝ} (hK : Convex ℝ K) (ho : IsOpen K) (hα : 0 < α)
    (hd : ∀ x v : ι → ℝ, ∀ t : ℝ, x + t • v ∈ K →
      HasDerivAt (fun s : ℝ => f (x + s • v)) (grad (x + t • v) ⬝ᵥ v) t)
    (hd' : ∀ x v : ι → ℝ, ∀ t : ℝ, x + t • v ∈ K →
      HasDerivAt (fun s : ℝ => grad (x + s • v) ⬝ᵥ v) (v ⬝ᵥ (H (x + t • v) *ᵥ v)) t) :
    ExpConcaveOn K α f ↔ ∀ x ∈ K, ∀ v, α * (grad x ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ (H x *ᵥ v) := by
  let L : (ι → ℝ) → (ι → ℝ) → ℝ →ᵃ[ℝ] (ι → ℝ) := fun x v => AffineMap.lineMap x (x + v)
  have hL (x v : ι → ℝ) (t : ℝ) : L x v t = x + t • v := by
    simp [L, AffineMap.lineMap_apply_module', add_comm]
  have hline (x v : ι → ℝ) :
      ConcaveOn ℝ (L x v ⁻¹' K) ((fun z => Real.exp (-α * f z)) ∘ L x v) ↔
      ∀ t ∈ L x v ⁻¹' K, α * (grad (L x v t) ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ (H (L x v t) *ᵥ v) := by
    refine exp_concave_line_iff (a := fun t => f (L x v t))
      (b := fun t => grad (L x v t) ⬝ᵥ v) (c := fun t => v ⬝ᵥ (H (L x v t) *ᵥ v))
      (hK.affine_preimage (L x v)) (ho.preimage AffineMap.lineMap_continuous) hα ?_ ?_
    · intro t ht
      simp only [Set.mem_preimage, hL] at ht ⊢
      exact hd x v t ht
    · intro t ht
      simp only [Set.mem_preimage, hL] at ht ⊢
      exact hd' x v t ht
  unfold ExpConcaveOn
  constructor
  · intro hc x hx v
    simpa [hL] using (hline x v).mp (hc.comp_affineMap (L x v)) 0 (by simpa [hL] using hx)
  · intro h
    refine ⟨hK, ?_⟩
    intro x hx y hy a b ha hb hab
    have hc := (hline x (y - x)).mpr (fun t ht => h _ ht (y - x))
    have hh := hc.2 (x := 0) (y := 1) (by simpa [hL] using hx) (by simpa [hL] using hy) ha hb hab
    have he : x + b • (y - x) = a • x + b • y := by
      rw [show a = 1 - b from eq_sub_of_add_eq hab, sub_smul, one_smul, smul_sub]
      abel
    simpa [Function.comp_def, hL, he] using hh

end LeanOCO.Chapter04
