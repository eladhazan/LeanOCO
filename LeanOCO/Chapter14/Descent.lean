module

public import LeanOCO.Chapter02.Descent
public import LeanOCO.Chapter09.NoFreeLunch

/-!
# Projected gradients and non-convex descent

Hazan, *Introduction to Online Convex Optimization*, §§14.1–14.4.
We reuse the Hilbert projection and upper quadratic model of Chapter 2.
No lower model, minimizer or convexity of the objective is required.
-/

@[expose] public section

namespace LeanOCO.Chapter14

open Chapter02 Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

section Projected

variable {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K) (hK : Convex ℝ K)
  {η β : ℝ} {x : E}

/-- Definition 14.2. Supply the gradient vector at x as the argument g. -/
noncomputable def pg (η : ℝ) (x g : E) : E :=
  η⁻¹ • (x - projection hne hcl hK (x - η • g))

/-- A projected gradient step is an ordinary step followed by projection. -/
theorem pg_step (hη : 0 < η) (x g : E) :
    x - η • pg hne hcl hK η x g = projection hne hcl hK (x - η • g) := by
  rw [pg, smul_inv_smul₀ hη.ne', sub_sub_cancel]

theorem pg_step_mem (hη : 0 < η) (x g : E) :
    x - η • pg hne hcl hK η x g ∈ K := by
  rw [pg_step hne hcl hK hη]
  exact (projection_spec hne hcl hK _).mem

theorem pg_zero (hx : x ∈ K) (η : ℝ) : pg hne hcl hK η x 0 = 0 := by
  have hp : IsProjection K x x := ⟨hx, fun y _ => by simp⟩
  simp [pg, (projection_spec hne hcl hK x).unique hp hK]

/-- Varying the supplied gradient at a fixed point cannot amplify its change. -/
theorem pg_nonexpansive (hη : 0 < η) (x g h : E) :
    ‖pg hne hcl hK η x g - pg hne hcl hK η x h‖ ≤ ‖g - h‖ := by
  apply le_of_mul_le_mul_left _ hη
  have hp := (projection_spec hne hcl hK (x - η • h)).nonexpansive
    (projection_spec hne hcl hK (x - η • g)) hK
  rw [← pg_step hne hcl hK hη, ← pg_step hne hcl hK hη,
    sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, ← smul_sub, ← smul_sub,
    norm_smul, norm_smul, Real.norm_of_nonneg hη.le] at hp
  exact hp

/-- Lemma 14.7. Apply projection optimality with the current point as comparator. -/
theorem pg_inner (hη : 0 < η) (hx : x ∈ K) (g : E) :
    ‖pg hne hcl hK η x g‖ ^ 2 ≤ inner ℝ g (pg hne hcl hK η x g) := by
  have hp := (projection_spec hne hcl hK (x - η • g)).inner_le_zero hK hx
  rw [← pg_step hne hcl hK hη, sub_sub_sub_cancel_left, sub_sub_cancel,
    ← smul_sub, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq] at hp
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right hp hη) hη)

/-- One step of the inner loop, retaining its exact dependence on the step size. -/
theorem pg_descent (hη : 0 < η) (hx : x ∈ K) {f : E → ℝ} {g : E}
    (hs : ∀ y ∈ K, f y ≤ f x + inner ℝ g (y - x) + β / 2 * ‖y - x‖ ^ 2) :
    f (x - η • pg hne hcl hK η x g) - f x ≤
      -(η - β * η ^ 2 / 2) * ‖pg hne hcl hK η x g‖ ^ 2 := by
  have hy := hs _ (pg_step_mem hne hcl hK hη x g)
  rw [sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    norm_neg, norm_smul, Real.norm_of_nonneg hη.le] at hy
  linarith only [hy, mul_le_mul_of_nonneg_left (pg_inner hne hcl hK hη hx g) hη.le]

end Projected

section Offline

open Chapter09

/-- Algorithm 40 reuses the iterates of Algorithm 4. The random seed indexes
a point before an update. In particular, seed zero selects the initial point. -/
noncomputable def gdOutput {K : Set E} (hne : K.Nonempty) (hcl : IsClosed K)
    (hK : Convex ℝ K) (g : E → E) (η : ℕ → ℝ) (a : E) {T : ℕ} (i : Fin T) : E :=
  basicGD (projection hne hcl hK) g η a i.val

/-- In the absence of constraints the projection is the identity. -/
theorem projection_univ (y : E) :
    projection Set.univ_nonempty isClosed_univ convex_univ y = y := by
  apply (projection_spec _ _ _ y).unique _ convex_univ
  exact ⟨Set.mem_univ _, fun u _ => by simp⟩

/-- The unconstrained projected gradient is the supplied gradient. -/
theorem pg_univ {η : ℝ} (hη : 0 < η) (x g : E) :
    pg Set.univ_nonempty isClosed_univ convex_univ η x g = g := by
  rw [pg, projection_univ, sub_sub_cancel, inv_smul_smul₀ hη.ne']

variable {f : E → ℝ} {g : E → E} {β M : ℝ} {T : ℕ}

/-- The descent estimate before averaging. The initial minus final objective
value controls the sum of squared gradients. -/
theorem offline_energy (hβ : 0 < β) (hs : UpperModelOn Set.univ f g β)
    (a : E) (T : ℕ) :
    let x := basicGD (projection Set.univ_nonempty isClosed_univ convex_univ)
      g (fun _ => 1 / β) a
    ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤ 2 * β * (f (x 0) - f (x T)) := by
  intro x
  have hη : 0 < 1 / β := by positivity
  have step (t : ℕ) : ‖g (x t)‖ ^ 2 ≤ 2 * β * (f (x t) - f (x (t+1))) := by
    have h := pg_descent Set.univ_nonempty isClosed_univ convex_univ hη
      (Set.mem_univ (x t)) (hs _ (Set.mem_univ (x t)))
    have he : x (t+1) = x t - (1 / β) • g (x t) := by
      unfold x
      rw [basicGD, projection_univ]
    rw [pg_univ hη, ← he, show 1 / β - β * (1 / β) ^ 2 / 2 = 1 / (2 * β) by
      field_simp
      ring] at h
    field_simp at h
    linarith only [h]
  have hsum := sum_le_sum (s := range T) (fun t _ => step t)
  rw [← mul_sum, sum_range_sub' (fun t => f (x t))] at hsum
  exact hsum

/-- Theorem 14.3. The uniform output of Algorithm 40 has mean squared
gradient at most 4Mβ/T, with the sample drawn from exactly T iterates. -/
theorem offline_descent [NeZero T] (hβ : 0 < β) (hs : UpperModelOn Set.univ f g β)
    (hb : ∀ x, |f x| ≤ M) (a : E) :
    (uniform (Fin T)).avg (fun i =>
      ‖g (gdOutput Set.univ_nonempty isClosed_univ convex_univ
        g (fun _ => 1 / β) a i)‖ ^ 2) ≤ 4 * M * β / T := by
  let x := basicGD (projection Set.univ_nonempty isClosed_univ convex_univ)
    g (fun _ => 1 / β) a
  have hgap : f (x 0) - f (x T) ≤ 2 * M := by
    linarith only [(abs_le.mp (hb (x 0))).2, (abs_le.mp (hb (x T))).1]
  have hsum : ∑ t ∈ range T, ‖g (x t)‖ ^ 2 ≤ 4 * M * β := by
    exact (offline_energy hβ hs a T).trans
      ((mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * β)).trans_eq (by ring))
  simp only [Law.avg, uniform, Fintype.card_fin, gdOutput]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun t => ‖g (x t)‖ ^ 2), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Selecting the smallest gradient norm among the same T points gives
the deterministic version following Theorem 14.3. -/
theorem offline_min [NeZero T] (hβ : 0 < β) (hs : UpperModelOn Set.univ f g β)
    (hb : ∀ x, |f x| ≤ M) (a : E) :
    let x : Fin T → E := gdOutput Set.univ_nonempty isClosed_univ convex_univ
      g (fun _ => 1 / β) a
    ∃ i, (∀ j, ‖g (x i)‖ ≤ ‖g (x j)‖) ∧ ‖g (x i)‖ ^ 2 ≤ 4 * M * β / T := by
  intro x
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun j => ‖g (x j)‖) univ_nonempty
  refine ⟨i, fun j => hi j (mem_univ _), ?_⟩
  have h := (uniform (Fin T)).avg_mono (f := fun _ => ‖g (x i)‖ ^ 2)
    (g := fun j => ‖g (x j)‖ ^ 2) (fun j => pow_le_pow_left₀ (norm_nonneg _) (hi j (mem_univ _)) 2)
  rw [Law.avg_const] at h
  exact h.trans (offline_descent hβ hs hb a)

end Offline

end LeanOCO.Chapter14
