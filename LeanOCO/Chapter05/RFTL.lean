module

public import LeanOCO.Basic

/-!
# Regularized follow the leader

Hazan, *Introduction to Online Convex Optimization*, §§5.1–5.2.
Rounds start at zero. The initial point minimizes the regularizer and the
last update is `x T`. This formulation allows arbitrary minimizing ties.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algorithm 13 uses the gradient vectors from the previous rounds. -/
noncomputable def rftlObjective (R : E → ℝ) (g : ℕ → E) (η : ℝ) (t : ℕ) (z : E) : ℝ :=
  R z + η * ∑ s ∈ range t, inner ℝ (g s) z

/-- Algorithm 13, including the initial minimization of `R` at time zero. -/
structure IsRFTLRun (K : Set E) (R : E → ℝ) (g x : ℕ → E) (η : ℝ) (T : ℕ) : Prop where
  positive : 0 < η
  mem : ∀ t ≤ T, x t ∈ K
  optimal : ∀ t ≤ T, ∀ u ∈ K, rftlObjective R g η t (x t) ≤ rftlObjective R g η t u

variable {K : Set E} {R : E → ℝ} {g x : ℕ → E} {η : ℝ} {T : ℕ} {u : E}
variable {f : ℕ → E → ℝ} {D G : ℝ}

theorem rftlObjective_succ (R : E → ℝ) (g : ℕ → E) (η : ℝ) (t : ℕ) (z : E) :
    rftlObjective R g η (t + 1) z = rftlObjective R g η t z + η * inner ℝ (g t) z := by
  unfold rftlObjective
  rw [sum_range_succ, mul_add, add_assoc]

/-- The minimizations in Algorithm 13 are attained on nonempty compact
domains. For a fixed gradient sequence, each objective only uses its past. -/
theorem exists_rftlRun (hc : IsCompact K) (hne : K.Nonempty)
    (hR : ContinuousOn R K) (hη : 0 < η) (g : ℕ → E) (T : ℕ) :
    ∃ x, IsRFTLRun K R g x η T := by
  have hex : ∀ t : ℕ, ∃ y ∈ K, ∀ z ∈ K,
      rftlObjective R g η t y ≤ rftlObjective R g η t z := by
    intro t
    have hcont : ContinuousOn (rftlObjective R g η t) K := by
      unfold rftlObjective
      exact hR.add (continuous_const.mul
        (continuous_finsetSum _ fun _ _ => continuous_const.inner continuous_id)).continuousOn
    obtain ⟨y, hy, hm⟩ := hc.exists_isMinOn hne hcont
    exact ⟨y, hy, fun z hz => hm hz⟩
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice hex
  exact ⟨x, hη, fun t _ => (hx t).1, fun t _ => (hx t).2⟩

/-- Lemma 5.4, multiplied by the positive learning rate. -/
theorem IsRFTLRun.be_the_leader (run : IsRFTLRun K R g x η T) (hu : u ∈ K) :
    R (x 0) + η * ∑ t ∈ range T, inner ℝ (g t) (x (t + 1)) ≤
      R u + η * ∑ t ∈ range T, inner ℝ (g t) u := by
  suffices ∀ n ≤ T, ∀ z ∈ K, R (x 0) + η * ∑ t ∈ range n, inner ℝ (g t) (x (t + 1)) ≤
      rftlObjective R g η n z from this T le_rfl u hu
  intro n
  induction n with
  | zero =>
    intro hn z hz
    simpa [rftlObjective] using run.optimal 0 hn z hz
  | succ n ih =>
    intro hn z hz
    refine le_trans ?_ (run.optimal (n + 1) hn z hz)
    rw [sum_range_succ, mul_add, ← add_assoc, rftlObjective_succ]
    exact add_le_add (ih (Nat.le_of_succ_le hn) _ (run.mem (n + 1) hn)) le_rfl

/-- Lemma 5.3 with the comparator-specific regularization term retained.
The supporting inequality is used only at the actual plays. -/
theorem IsRFTLRun.regret_le_stability (run : IsRFTLRun K R g x η T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (∑ t ∈ range T, inner ℝ (g t) (x t - x (t + 1))) + (R u - R (x 0)) / η := by
  have hlin : ∑ t ∈ range T, (f t (x t) - f t u) ≤
      ∑ t ∈ range T, inner ℝ (g t) (x t - u) := by
    apply sum_le_sum
    intro t ht
    have hs := hsub t (mem_range.mp ht)
    rw [inner_sub_right] at hs ⊢
    linarith only [hs]
  refine hlin.trans ?_
  rw [← sub_le_iff_le_add', le_div_iff₀ run.positive]
  simp only [inner_sub_right, sum_sub_distrib]
  linarith only [run.be_the_leader hu]

/-- Lemma 5.3 in its stated form, with `D` bounding the regularizer diameter. -/
theorem IsRFTLRun.regret_le_diameter (run : IsRFTLRun K R g x η T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hd : ∀ a ∈ K, ∀ b ∈ K, R a - R b ≤ D ^ 2) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (∑ t ∈ range T, inner ℝ (g t) (x t - x (t + 1))) + D ^ 2 / η :=
  (run.regret_le_stability hu hsub).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (hd u hu _ (run.mem 0 (Nat.zero_le T))) run.positive.le))

/-- Local geometry from §5.1. The derivative of `R` at `x (t+1)` in the
direction of `x t` is the difference of the function values minus half
the squared primal length. This is the book's Bregman identity, expressed
using a one-sided limit to allow boundary points. Only the dual pairing
bound and these directional identities are needed from the local norms. -/
structure LocalGeometry (R : E → ℝ) (x : ℕ → E) (p q : ℕ → E → ℝ) (T : ℕ) : Prop where
  directional : ∀ t < T,
    Tendsto (fun a : ℝ =>
      (R (x (t + 1) + a • (x t - x (t + 1))) - R (x (t + 1))) / a)
      (𝓝[>] 0) (𝓝 (R (x t) - R (x (t + 1)) - p t (x t - x (t + 1)) ^ 2 / 2))
  pairing : ∀ t < T, ∀ v w, inner ℝ v w ≤ q t v * p t w

variable {p q : ℕ → E → ℝ}

/-- The linear part of the objective has an exact directional expansion. -/
private theorem objective_chord (R : E → ℝ) (g : ℕ → E) (η : ℝ) (n : ℕ) (y z : E)
    (a : ℝ) :
    rftlObjective R g η n (y + a • (z - y)) - rftlObjective R g η n y =
      R (y + a • (z - y)) - R y +
      a * (rftlObjective R g η n z - rftlObjective R g η n y - (R z - R y)) := by
  simp only [rftlObjective, inner_add_right, real_inner_smul_right, inner_sub_right,
    sum_add_distrib, ← mul_sum, sum_sub_distrib]
  ring

/-- At the next minimizer, the derivative towards the current play is
nonnegative by feasible one-sided variation. This proves the lower bound
on the objective gap used in equation (5.2). -/
theorem IsRFTLRun.growth (run : IsRFTLRun K R g x η T) (hK : Convex ℝ K)
    (geom : LocalGeometry R x p q T) {t : ℕ} (ht : t < T) :
    p t (x t - x (t + 1)) ^ 2 / 2 ≤
      rftlObjective R g η (t + 1) (x t) - rftlObjective R g η (t + 1) (x (t + 1)) := by
  let y := x (t + 1)
  let z := x t
  let F := rftlObjective R g η (t + 1)
  have hlim := geom.directional t ht
  have hn : R z - R y - (F z - F y) ≤ R z - R y - p t (z - y) ^ 2 / 2 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
      with a (ha : 0 < a) (ha' : a < 1)
    have hmem : y + a • (z - y) ∈ K := by
      rw [show y + a • (z - y) = (1 - a) • y + a • z by
        rw [sub_smul, one_smul, smul_sub]
        abel]
      exact hK (run.mem (t+1) ht) (run.mem t ht.le) (sub_nonneg.mpr ha'.le) ha.le (by ring)
    have hopt : 0 ≤ F (y + a • (z - y)) - F y :=
      sub_nonneg.mpr (run.optimal (t+1) ht _ hmem)
    unfold F at hopt
    rw [objective_chord] at hopt
    apply (le_div_iff₀ ha).2
    change (R z - R y - (F z - F y)) * a ≤ R (y + a • (z - y)) - R y
    unfold F
    linarith only [hopt]
  exact (sub_le_sub_iff_left _).mp hn

/-- Stability is a consequence of two consecutive minimizations, the
directional identity for the regularizer and the generalized Cauchy bound. -/
theorem IsRFTLRun.stability_le (run : IsRFTLRun K R g x η T) (hK : Convex ℝ K)
    (geom : LocalGeometry R x p q T) {t : ℕ} (ht : t < T) :
    inner ℝ (g t) (x t - x (t+1)) ≤ 2 * η * q t (g t) ^ 2 := by
  have hg := run.growth hK geom ht
  rw [rftlObjective_succ, rftlObjective_succ] at hg
  have hprev := run.optimal t ht.le _ (run.mem (t+1) ht)
  have hpair := geom.pairing t ht (g t) (x t - x (t+1))
  have hη := run.positive
  apply le_of_mul_le_mul_left _ hη
  rw [inner_sub_right] at hpair ⊢
  linarith only [hg, hprev, mul_le_mul_of_nonneg_left hpair hη.le,
    sq_nonneg (p t (x t - x (t+1)) - 2 * η * q t (g t))]

/-- Theorem 5.2. The local norms can vary from one segment to another. -/
theorem IsRFTLRun.regret_le (run : IsRFTLRun K R g x η T) (hK : Convex ℝ K)
    (geom : LocalGeometry R x p q T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      2 * η * (∑ t ∈ range T, q t (g t) ^ 2) + (R u - R (x 0)) / η := by
  refine (run.regret_le_stability hu hsub).trans (add_le_add ?_ le_rfl)
  rw [mul_sum]
  exact sum_le_sum fun _ ht => run.stability_le hK geom (mem_range.mp ht)

/-- The tuned learning rate in Theorem 5.2. -/
noncomputable def rftlRate (D G : ℝ) (T : ℕ) : ℝ :=
  D / (G * Real.sqrt (2 * T))

/-- Theorem 5.2, second display. Here `D` bounds the diameter relative to
the regularizer and `G` bounds the gradient lengths in the local dual norms. -/
theorem IsRFTLRun.regret_le_tuned (run : IsRFTLRun K R g x (rftlRate D G T) T)
    (hK : Convex ℝ K) (geom : LocalGeometry R x p q T) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hd : ∀ a ∈ K, ∀ b ∈ K, R a - R b ≤ D ^ 2)
    (hg : ∀ t < T, 0 ≤ q t (g t) ∧ q t (g t) ≤ G) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 2 * D * G * Real.sqrt (2 * T) := by
  have hs : ∑ t ∈ range T, q t (g t) ^ 2 ≤ T * G ^ 2 := by
    calc
      _ ≤ ∑ _t ∈ range T, G ^ 2 := by
        apply sum_le_sum
        intro t ht
        obtain ⟨hl, hu'⟩ := hg t (mem_range.mp ht)
        exact pow_le_pow_left₀ hl hu' 2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hr := hd u hu _ (run.mem 0 (Nat.zero_le T))
  refine (run.regret_le hK geom hu hsub).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) run.positive.le))
    (div_le_div_of_nonneg_right hr run.positive.le)).trans ?_
  apply le_of_eq
  unfold rftlRate
  have hroot : 0 < Real.sqrt (2 * (T : ℝ)) := by positivity
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ 2 * (T : ℝ) by positivity)]

/-- Concrete instance of the abstract local geometry. For the half squared
Euclidean distance the primal and dual local norms are both the usual norm. -/
theorem euclideanGeometry (c : E) (x : ℕ → E) (T : ℕ) :
    LocalGeometry (fun z => ‖z - c‖ ^ 2 / 2) x (fun _ z => ‖z‖) (fun _ z => ‖z‖) T := by
  refine ⟨?_, fun _ _ v w => real_inner_le_norm v w⟩
  intro t _
  let y := x (t + 1)
  let z := x t
  change Tendsto (fun a : ℝ => (‖y + a • (z - y) - c‖ ^ 2 / 2 - ‖y - c‖ ^ 2 / 2) / a)
    (𝓝[>] 0) (𝓝 (‖z - c‖ ^ 2 / 2 - ‖y - c‖ ^ 2 / 2 - ‖z - y‖ ^ 2 / 2))
  have hd : ‖z - c‖ ^ 2 / 2 - ‖y - c‖ ^ 2 / 2 - ‖z - y‖ ^ 2 / 2 =
      inner ℝ (y - c) (z - y) := by
    rw [show z - c = (y - c) + (z - y) by abel, norm_add_sq_real]
    ring
  rw [hd]
  have ha0 : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have htend : Tendsto (fun a : ℝ => inner ℝ (y - c) (z - y) + a * (‖z - y‖ ^ 2 / 2))
      (𝓝[>] 0) (𝓝 (inner ℝ (y - c) (z - y))) := by
    simpa using (tendsto_const_nhds (x := inner ℝ (y - c) (z - y))).add
      (ha0.mul (tendsto_const_nhds (x := ‖z - y‖ ^ 2 / 2)))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  apply (eq_div_iff ha.ne').2
  rw [show y + a • (z - y) - c = (y - c) + a • (z - y) by abel,
    norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  ring

end LeanOCO.Chapter05
