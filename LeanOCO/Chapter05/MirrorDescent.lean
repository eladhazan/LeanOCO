module

public import LeanOCO.Chapter05.Bregman

/-!
# Agile online mirror descent

Algorithm 14 and Theorem 5.6, Hazan, *Introduction to Online Convex Optimization*,
§5.3 (arXiv:1909.05207v3). Round zero corresponds to the first play in the book.

The direction of the Bregman divergence matters for a nonquadratic regularizer.
The two regret bounds below state separately which curvature inequality is used.
The one-round example at the end tests the constants in the printed statement.
-/

@[expose] public section

namespace LeanOCO.Chapter05

open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Agile Algorithm 14. The auxiliary points need not belong to the feasible set.
The projection is expressed by minimization, with no first-order assumption. -/
structure IsAgileOMDRun (K : Set E) (R : E → ℝ) (dR : E → E) (η : ℝ) (T : ℕ)
    (x y g : ℕ → E) : Prop where
  start : dR (y 0) = 0
  mem : ∀ t ≤ T, x t ∈ K
  proj : ∀ t ≤ T, ∀ z ∈ K, bregman R dR (x t) (y t) ≤ bregman R dR z (y t)
  step : ∀ t < T, dR (y (t + 1)) = dR (x t) - η • g t

variable {K : Set E} {R : E → ℝ} {dR : E → E} {η : ℝ} {T : ℕ}
    {x y g : ℕ → E} {u : E} {f : ℕ → E → ℝ}

/-- The variational inequality for the next projection. -/
theorem IsAgileOMDRun.one_step (run : IsAgileOMDRun K R dR η T x y g)
    (hK : Convex ℝ K) (hcont : ContinuousOn dR K)
    (hs : ∀ a ∈ K, ∀ b ∈ K, R a + inner ℝ (dR a) (b - a) ≤ R b)
    {t : ℕ} (ht : t < T) (hu : u ∈ K) :
    η * inner ℝ (g t) (x (t + 1) - u) ≤
      bregman R dR u (x t) - bregman R dR u (x (t + 1)) -
        bregman R dR (x (t + 1)) (x t) := by
  have hx := run.mem (t + 1) ht
  have hp := bregman_stationary hK hx hu (hcont _ hx)
    (fun w hw => hs w hw _ hx) (run.proj (t + 1) ht)
  rw [run.step t ht, inner_sub_left, inner_sub_left, real_inner_smul_left] at hp
  have h3 := bregman_three_point R dR u (x (t + 1)) (x t)
  rw [inner_sub_left] at h3
  rw [← neg_sub u (x (t + 1)), inner_neg_right]
  linarith only [hp, h3]

/-- Sum the one-step inequalities while retaining the actual cost of movement. -/
theorem IsAgileOMDRun.regret_le_movement (run : IsAgileOMDRun K R dR η T x y g)
    (hη : 0 < η) (hK : Convex ℝ K) (hcont : ContinuousOn dR K)
    (hs : ∀ a ∈ K, ∀ b ∈ K, R a + inner ℝ (dR a) (b - a) ≤ R b)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    {cost : ℕ → ℝ} (hc : ∀ t < T, η * inner ℝ (g t) (x t - x (t + 1)) -
      bregman R dR (x (t + 1)) (x t) ≤ cost t) :
    η * ∑ t ∈ range T, (f t (x t) - f t u) ≤
      R u - R (x 0) + ∑ t ∈ range T, cost t := by
  let B := fun i => bregman R dR u (x i)
  have hfirst : B 0 ≤ R u - R (x 0) := by
    have hx := run.mem 0 (Nat.zero_le T)
    have hp := bregman_stationary hK hx hu (hcont _ hx)
      (fun w hw => hs w hw _ hx) (run.proj 0 (Nat.zero_le T))
    rw [run.start, sub_zero] at hp
    exact sub_le_self _ hp
  have hlast : 0 ≤ B T := bregman_nonneg (hs _ (run.mem T le_rfl) _ hu)
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ range T, (B t - B (t+1) + cost t) := by
      apply sum_le_sum
      intro t ht
      have h := mem_range.mp ht
      have h₁ := run.one_step hK hcont hs h hu
      have h₂ := hc t h
      have h₃ := mul_le_mul_of_nonneg_left (hsub t h) hη.le
      rw [inner_sub_right] at h₁ h₂ h₃
      unfold B
      linarith only [h₁, h₂, h₃]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_range_sub' B]
      exact add_le_add ((sub_le_self _ hlast).trans hfirst) le_rfl

/-- Corrected Theorem 5.6 with local measurements for the forward divergence.
Here d t measures the step and G t bounds the dual norm of the gradient.
Only a pairing bound for the actual displacement is required. -/
theorem IsAgileOMDRun.regret_le (run : IsAgileOMDRun K R dR η T x y g)
    (hη : 0 < η) (hK : Convex ℝ K) (hcont : ContinuousOn dR K)
    (hs : ∀ a ∈ K, ∀ b ∈ K, R a + inner ℝ (dR a) (b - a) ≤ R b)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    {d G : ℕ → ℝ}
    (hpair : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G t * d t)
    (hcurv : ∀ t < T, d t ^ 2 / 2 ≤ bregman R dR (x (t+1)) (x t)) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (R u - R (x 0)) / η + η / 2 * ∑ t ∈ range T, G t ^ 2 := by
  have h := run.regret_le_movement hη hK hcont hs hu hsub
    (cost := fun t => η ^ 2 / 2 * G t ^ 2) (by
      intro t ht
      linarith only [hcurv t ht, mul_le_mul_of_nonneg_left (hpair t ht) hη.le,
        sq_nonneg (η * G t - d t)])
  rw [← mul_sum] at h
  apply le_of_mul_le_mul_left _ hη
  rw [mul_add, mul_div_cancel₀ _ hη.ne']
  linarith only [h]

/-- With the reversed local geometry used in §5.1, the movement is controlled
by the variational inequality with the previous play as comparator. -/
theorem IsAgileOMDRun.regret_le_reverse (run : IsAgileOMDRun K R dR η T x y g)
    (hη : 0 < η) (hK : Convex ℝ K) (hcont : ContinuousOn dR K)
    (hs : ∀ a ∈ K, ∀ b ∈ K, R a + inner ℝ (dR a) (b - a) ≤ R b)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    {d G : ℕ → ℝ}
    (hpair : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G t * d t)
    (hcurv : ∀ t < T, d t ^ 2 / 2 ≤ bregman R dR (x t) (x (t+1))) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (R u - R (x 0)) / η + 2 * η * ∑ t ∈ range T, G t ^ 2 := by
  have h := run.regret_le_movement hη hK hcont hs hu hsub
    (cost := fun t => 2 * η ^ 2 * G t ^ 2) (by
      intro t ht
      have hprev := run.mem t ht.le
      have hp := run.one_step hK hcont hs ht hprev
      rw [← neg_sub (x t) (x (t+1)), inner_neg_right] at hp
      rw [bregman_self] at hp
      have hpos := bregman_nonneg (hs _ hprev _ (run.mem (t+1) ht))
      linarith only [hp, hpos, hcurv t ht, mul_le_mul_of_nonneg_left (hpair t ht) hη.le,
        sq_nonneg (2 * η * G t - d t)])
  rw [← mul_sum] at h
  apply le_of_mul_le_mul_left _ hη
  rw [mul_add, mul_div_cancel₀ _ hη.ne']
  linarith only [h]

variable {D G : ℝ}

/-- Tuning with the forward divergence. A single bound `G` applies
to the dual norms on all rounds. -/
theorem IsAgileOMDRun.regret_le_tuned
    (run : IsAgileOMDRun K R dR (2 * D / (G * Real.sqrt (2 * T))) T x y g)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hK : Convex ℝ K) (hcont : ContinuousOn dR K)
    (hs : ∀ a ∈ K, ∀ b ∈ K, R a + inner ℝ (dR a) (b - a) ≤ R b)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hd : ∀ a ∈ K, ∀ b ∈ K, R a - R b ≤ D ^ 2)
    {d : ℕ → ℝ} (hpair : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G * d t)
    (hcurv : ∀ t < T, d t ^ 2 / 2 ≤ bregman R dR (x (t+1)) (x t)) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ D * G * Real.sqrt (2 * T) := by
  have hroot : 0 < Real.sqrt (2 * (T : ℝ)) := by positivity
  have hη : 0 < 2 * D / (G * Real.sqrt (2 * T)) := by positivity
  refine (run.regret_le hη hK hcont hs hu hsub (G := fun _ => G) hpair hcurv).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right
    (hd u hu _ (run.mem 0 (Nat.zero_le T))) hη.le) le_rfl).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  apply le_of_eq
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ 2 * (T : ℝ) by positivity)]

/-- Tuning with the local divergence in §5.1. -/
theorem IsAgileOMDRun.regret_le_reverse_tuned
    (run : IsAgileOMDRun K R dR (D / (G * Real.sqrt (2 * T))) T x y g)
    (hD : 0 < D) (hG : 0 < G) (hT : 0 < T)
    (hK : Convex ℝ K) (hcont : ContinuousOn dR K)
    (hs : ∀ a ∈ K, ∀ b ∈ K, R a + inner ℝ (dR a) (b - a) ≤ R b)
    (hu : u ∈ K) (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u)
    (hd : ∀ a ∈ K, ∀ b ∈ K, R a - R b ≤ D ^ 2)
    {d : ℕ → ℝ} (hpair : ∀ t < T, inner ℝ (g t) (x t - x (t+1)) ≤ G * d t)
    (hcurv : ∀ t < T, d t ^ 2 / 2 ≤ bregman R dR (x t) (x (t+1))) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 2 * D * G * Real.sqrt (2 * T) := by
  have hroot : 0 < Real.sqrt (2 * (T : ℝ)) := by positivity
  have hη : 0 < D / (G * Real.sqrt (2 * T)) := by positivity
  refine (run.regret_le_reverse hη hK hcont hs hu hsub (G := fun _ => G) hpair hcurv).trans ?_
  refine (add_le_add (div_le_div_of_nonneg_right
    (hd u hu _ (run.mem 0 (Nat.zero_le T))) hη.le) le_rfl).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  apply le_of_eq
  field_simp
  nlinarith only [Real.sq_sqrt (show 0 ≤ 2 * (T : ℝ) by positivity)]

/-- With the quadratic regularizer the pairing and curvature hypotheses
follow from Cauchy–Schwarz and the exact quadratic divergence formula. -/
theorem IsAgileOMDRun.quadratic_regret_le
    (run : IsAgileOMDRun K (fun z => ‖z‖ ^ 2 / 2) id η T x y g)
    (hη : 0 < η) (hK : Convex ℝ K) (hu : u ∈ K)
    (hsub : ∀ t < T, f t (x t) + inner ℝ (g t) (u - x t) ≤ f t u) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      (‖u‖ ^ 2 / 2 - ‖x 0‖ ^ 2 / 2) / η + η / 2 * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  refine run.regret_le hη hK continuousOn_id ?_ hu hsub
      (d := fun t => ‖x t - x (t+1)‖) (G := fun t => ‖g t‖)
      (fun t _ => real_inner_le_norm _ _) ?_
  · intro a _ b _
    have hb := bregman_quadratic b a
    unfold bregman at hb
    linarith only [hb, sq_nonneg ‖b - a‖]
  · intro t _
    rw [bregman_quadratic, norm_sub_rev]

private theorem quadratic_one_round {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let K := Set.Icc (-1 : ℝ) 1
    let x := fun t : ℕ => if t = 0 then (0 : ℝ) else -a
    let R := fun z : ℝ => ‖z‖ ^ 2 / 2
    let g := fun _ : ℕ => (1 : ℝ)
    IsAgileOMDRun K R id a 1 x x g := by
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro t _
    split
    · norm_num [Set.mem_Icc]
    · exact ⟨neg_le_neg ha', by linarith⟩
  · intro t _ z _
    rw [bregman_quadratic, bregman_quadratic, sub_self, norm_zero]
    norm_num
    positivity
  · intro t ht
    have h : t = 0 := by omega
    subst t
    simp

/-- In the displayed bound of Theorem 5.6, the two terms give only
`1/4 + 1/4` on this one-round run. The linear loss incurs regret `1`
against the minimizer `-1` on the closed interval `[-1, 1]`. -/
theorem printed_bound_counterexample :
    let K := Set.Icc (-1 : ℝ) 1
    let x := fun t : ℕ => if t = 0 then (0 : ℝ) else -1
    let R := fun z : ℝ => ‖z‖ ^ 2 / 2
    let g := fun _ : ℕ => (1 : ℝ)
    let f := fun (_ : ℕ) (z : ℝ) => z
    let u : ℝ := -1
    IsAgileOMDRun K R id 1 1 x x g ∧ u ∈ K ∧
    (∀ t < (1 : ℕ), ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) ∧
    1 / 4 * (∑ t ∈ range 1, ‖g t‖ ^ 2) + (R u - R (x 0)) / (2 * 1) <
      ∑ t ∈ range 1, (f t (x t) - f t u) := by
  dsimp only
  refine ⟨quadratic_one_round zero_le_one le_rfl, by norm_num [Set.mem_Icc], ?_, ?_⟩
  · intro t _ z _
    simp
  · norm_num

/-- The optimized display also fails. With the same loss and domain the
exact regularizer diameter is `√(1/2)` and the gradient has norm one.
At the prescribed rate the regret is still one. -/
theorem printed_tuned_bound_counterexample :
    let K := Set.Icc (-1 : ℝ) 1
    let D := Real.sqrt (1 / 2)
    let η := D / (1 * Real.sqrt 1)
    let x := fun t : ℕ => if t = 0 then (0 : ℝ) else -η
    let R := fun z : ℝ => ‖z‖ ^ 2 / 2
    let g := fun _ : ℕ => (1 : ℝ)
    let f := fun (_ : ℕ) (z : ℝ) => z
    let u : ℝ := -1
    IsAgileOMDRun K R id η 1 x x g ∧ u ∈ K ∧
    (∀ a ∈ K, ∀ b ∈ K, R a - R b ≤ D ^ 2) ∧ R u - R (x 0) = D ^ 2 ∧
    (∀ t < (1 : ℕ), ‖g t‖ = 1 ∧ ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) ∧
    D * 1 * Real.sqrt 1 < ∑ t ∈ range 1, (f t (x t) - f t u) := by
  have hd : Real.sqrt (1 / 2) < 1 := by
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  dsimp only
  simp only [Real.sqrt_one, mul_one, div_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ⟨quadratic_one_round (Real.sqrt_nonneg _) hd.le, by norm_num [Set.mem_Icc],
    ?_, by norm_num, ?_, ?_⟩
  · intro a ha b _
    have h : ‖a‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ha
    linarith only [pow_le_pow_left₀ (norm_nonneg a) h 2, sq_nonneg ‖b‖]
  · intro t _
    simp
  · simpa using hd

end LeanOCO.Chapter05
