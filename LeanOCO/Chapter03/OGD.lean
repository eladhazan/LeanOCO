module

public import LeanOCO.Chapter02.Projection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Online gradient descent

Algorithm 8 and Theorems 3.1 and 3.3 of Hazan, *Introduction to Online
Convex Optimization* (arXiv:1909.05207v3). Time starts at zero. The
subgradient inequalities need hold only at the actual plays. The arguments
work for every sequence of losses, including those chosen adaptively.
-/

@[expose] public section

namespace LeanOCO.Chapter03

open Finset LeanOCO.Chapter02

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Algorithm 8 with a projection map and a subgradient oracle. -/
noncomputable def ogd (proj : E → E) (x₀ : E) (η : ℕ → ℝ) (grad : ℕ → E → E) :
    ℕ → E
  | 0 => x₀
  | t + 1 =>
    let x := ogd proj x₀ η grad t
    proj (x - η t • grad t x)

/-- A finite run of Algorithm 8. The realized subgradients are `g t`. -/
structure IsOGDRun (K : Set E) (T : ℕ) (η : ℕ → ℝ) (x g : ℕ → E) : Prop where
  start : x 0 ∈ K
  step : ∀ t < T, IsProjection K (x t - η t • g t) (x (t + 1))

variable {K : Set E} {T : ℕ} {η : ℕ → ℝ} {x g : ℕ → E} {u : E}
variable {f : ℕ → E → ℝ} {D G α : ℝ}

/-- The recursive iterates satisfy the finite-run specification. -/
theorem ogd_isRun {proj : E → E} (hp : ∀ y, IsProjection K y (proj y))
    {x₀ : E} (h₀ : x₀ ∈ K) (T : ℕ) (η : ℕ → ℝ) (grad : ℕ → E → E) :
    IsOGDRun K T η (ogd proj x₀ η grad) (fun t => grad t (ogd proj x₀ η grad t)) := by
  constructor
  · simpa only [ogd] using h₀
  · intro t _
    rw [ogd]
    exact hp _

/-- Existence of an actual projected run for every oracle on a nonempty
closed convex domain in a real Hilbert space. -/
theorem exists_ogd_run [CompleteSpace E] (hcl : IsClosed K) (hK : Convex ℝ K)
    {x₀ : E} (h₀ : x₀ ∈ K) (T : ℕ) (η : ℕ → ℝ) (grad : ℕ → E → E) :
    ∃ x : ℕ → E, x 0 = x₀ ∧ IsOGDRun K T η x (fun t => grad t (x t)) := by
  have hne : K.Nonempty := ⟨x₀, h₀⟩
  exact ⟨ogd (projection hne hcl hK) x₀ η grad, rfl,
    ogd_isRun (projection_spec hne hcl hK) h₀ T η grad⟩

theorem IsOGDRun.mem (run : IsOGDRun K T η x g) : ∀ t ≤ T, x t ∈ K
  | 0, _ => run.start
  | t + 1, ht => (run.step t ht).mem

/-- Equations (3.3) and (3.5) with `w = 1 / η t`. -/
theorem IsOGDRun.two_inner_le (run : IsOGDRun K T η x g) (hK : Convex ℝ K)
    (hu : u ∈ K) {t : ℕ} (ht : t < T) (hg : ‖g t‖ ≤ G) (hη : 0 < η t)
    {w : ℝ} (hw : η t * w = 1) :
    2 * inner ℝ (g t) (x t - u) ≤
      w * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) + η t * G ^ 2 := by
  have hp := (run.step t ht).norm_sub_le hK hu
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [show x t - η t • g t - u = x t - u - η t • g t by abel,
      norm_sub_sq_real (x t - u) (η t • g t), real_inner_smul_right, real_inner_comm (g t),
      norm_smul, Real.norm_eq_abs, abs_of_pos hη] at hsq
  have hg2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
  apply le_of_mul_le_mul_left _ hη
  rw [mul_add, ← mul_assoc (η t) w, hw, one_mul]
  linarith only [hsq, mul_le_mul_of_nonneg_left hg2 (sq_nonneg (η t))]

/-- The two schedules use the same telescoping argument with different potentials. -/
private theorem telescope {r p : ℕ → ℝ} (hzero : p 0 = 0)
    (hstep : ∀ t < T, 2 * r t ≤ p (t + 1) - p t) :
    2 * (∑ t ∈ range T, r t) ≤ p T := by
  rw [mul_sum]
  calc
    _ ≤ ∑ t ∈ range T, (p (t + 1) - p t) :=
      sum_le_sum (fun t ht => hstep t (mem_range.mp ht))
    _ = p T := by rw [sum_range_sub, hzero, sub_zero]

/-- Theorem 3.1 uses no advance knowledge of the horizon. -/
noncomputable def ogdRate (D G : ℝ) (t : ℕ) : ℝ :=
  D / (G * Real.sqrt ((t : ℝ) + 1))

private theorem sqrt_increment (t : ℕ) :
    1 / Real.sqrt ((t : ℝ) + 1) ≤ 2 * (Real.sqrt ((t : ℝ) + 1) - Real.sqrt t) := by
  have h : 0 ≤ (t : ℝ) := by positivity
  have h' : 0 ≤ (t : ℝ) + 1 := by positivity
  apply (div_le_iff₀ (show 0 < Real.sqrt ((t : ℝ) + 1) by positivity)).2
  linarith only [Real.sq_sqrt h, Real.sq_sqrt h',
    sq_nonneg (Real.sqrt ((t : ℝ) + 1) - Real.sqrt t)]

/-- Theorem 3.1 against an arbitrary fixed comparator. -/
theorem IsOGDRun.regret_le (run : IsOGDRun K T (ogdRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z)
    (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ 3 / 2 * G * D * Real.sqrt T := by
  let p := fun t : ℕ => 3 * D * G * Real.sqrt t - G * Real.sqrt t / D * ‖x t - u‖ ^ 2
  have hstep : ∀ t < T, 2 * (f t (x t) - f t u) ≤ p (t + 1) - p t := by
    intro t ht
    let a := Real.sqrt (t : ℝ)
    let b := Real.sqrt ((t : ℝ) + 1)
    have hb : 0 < b := by unfold b; positivity
    have hab : a ≤ b := Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
    have hη : 0 < ogdRate D G t := by unfold ogdRate; positivity
    have hw : ogdRate D G t * (G * b / D) = 1 := by
      change D / (G * b) * (G * b / D) = 1
      field_simp
    have hin := run.two_inner_le hK hu ht (hg t ht) hη hw
    have hdiff : (G * b / D - G * a / D) * ‖x t - u‖ ^ 2 ≤ D * G * (b - a) := by
      have hw' : G * a / D ≤ G * b / D := by gcongr
      have hx := hd (x t) (run.mem t ht.le) u hu
      calc
        _ ≤ (G * b / D - G * a / D) * D ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sub_nonneg.mpr hw')
        _ = D * G * (b - a) := by field_simp
    have hcost : ogdRate D G t * G ^ 2 ≤ D * G * (2 * (b - a)) := by
      calc
        _ = D * G * (1 / b) := by
          change D / (G * b) * G ^ 2 = D * G * (1 / b)
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_increment t) (mul_pos hD hG).le
    have hlin := hsub t ht u hu
    rw [show u - x t = -(x t - u) by abel, inner_neg_right] at hlin
    simp only [p, Nat.cast_succ]
    change 2 * (f t (x t) - f t u) ≤
      3 * D * G * b - G * b / D * ‖x (t + 1) - u‖ ^ 2 -
      (3 * D * G * a - G * a / D * ‖x t - u‖ ^ 2)
    linarith only [hin, hdiff, hcost, hlin]
  have hsum := telescope (r := fun t => f t (x t) - f t u) (p := p) (by simp [p]) hstep
  have hp : p T ≤ 3 * D * G * Real.sqrt T := sub_le_self _ (by positivity)
  linarith only [hsum, hp]

/-- For strongly convex losses the growing inverse step matches the curvature. -/
noncomputable def ogdStrongRate (α : ℝ) (t : ℕ) : ℝ :=
  1 / (α * ((t : ℝ) + 1))

private noncomputable def logBudget (t : ℕ) : ℝ :=
  if t = 0 then 0 else 1 + Real.log t

/-- Each increment pays for one summand of the harmonic series. -/
private theorem log_increment (t : ℕ) :
    1 / ((t : ℝ) + 1) ≤ logBudget (t + 1) - logBudget t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [logBudget]
  · have ht' : 0 < (t : ℝ) := by positivity
    have hs : 0 < (t : ℝ) + 1 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht' hs)
    rw [Real.log_div ht'.ne' hs.ne'] at hlog
    have he : (t : ℝ) / ((t : ℝ) + 1) - 1 = -(1 / ((t : ℝ) + 1)) := by
      field_simp
      ring
    simp only [logBudget, Nat.succ_ne_zero, ht.ne', ite_false, Nat.cast_succ]
    linarith only [hlog, he]

/-- Theorem 3.3 against any comparator. The strong subgradient inequality
is exactly the curvature assumption used in (3.4). No diameter is needed. -/
theorem IsOGDRun.regret_le_log (run : IsOGDRun K T (ogdStrongRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hT : 0 < T) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K,
      f t (x t) + inner ℝ (g t) (z - x t) + α / 2 * ‖z - x t‖ ^ 2 ≤ f t z)
    (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ G ^ 2 / (2 * α) * (1 + Real.log T) := by
  let p := fun t : ℕ => G ^ 2 / α * logBudget t - α * t * ‖x t - u‖ ^ 2
  have hstep : ∀ t < T, 2 * (f t (x t) - f t u) ≤ p (t + 1) - p t := by
    intro t ht
    have hη : 0 < ogdStrongRate α t := by unfold ogdStrongRate; positivity
    have hw : ogdStrongRate α t * (α * ((t : ℝ) + 1)) = 1 := by
      unfold ogdStrongRate
      field_simp
    have hin := run.two_inner_le hK hu ht (hg t ht) hη hw
    have hcost : ogdStrongRate α t * G ^ 2 ≤
        G ^ 2 / α * (logBudget (t + 1) - logBudget t) := by
      calc
        _ = G ^ 2 / α * (1 / ((t : ℝ) + 1)) := by
          unfold ogdStrongRate
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (log_increment t) (by positivity)
    have hlin := hsub t ht u hu
    rw [norm_sub_rev u (x t), show u - x t = -(x t - u) by abel, inner_neg_right] at hlin
    simp only [p, Nat.cast_succ]
    linarith only [hin, hcost, hlin]
  have hsum := telescope (r := fun t => f t (x t) - f t u) (p := p)
    (by simp [p, logBudget]) hstep
  have hp : p T ≤ G ^ 2 / α * (1 + Real.log T) := by
    simp only [p, logBudget, hT.ne', ite_false]
    exact sub_le_self _ (by positivity)
  have he : G ^ 2 / (2 * α) * (1 + Real.log T) =
      (G ^ 2 / α * (1 + Real.log T)) / 2 := by ring
  rw [he]
  linarith only [hsum, hp]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem regret_best_of_forall (hx : x 0 ∈ K) {B : ℝ}
    (h : ∀ z ∈ K, ∑ t ∈ range T, (f t (x t) - f t z) ≤ B) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤ B := by
  let _ : Nonempty K := ⟨⟨x 0, hx⟩⟩
  apply sub_le_comm.mp
  apply le_ciInf
  intro z
  have hz := h z z.property
  rw [sum_sub_distrib] at hz
  exact sub_le_comm.mp hz

/-- Theorem 3.1 with the infimum over all fixed decisions in hindsight. -/
theorem IsOGDRun.regret_le_best (run : IsOGDRun K T (ogdRate D G) x g)
    (hK : Convex ℝ K) (hD : 0 < D) (hG : 0 < G)
    (hd : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K, f t (x t) + inner ℝ (g t) (z - x t) ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤
      3 / 2 * G * D * Real.sqrt T :=
  regret_best_of_forall run.start (fun _ hz => run.regret_le hK hD hG hd hg hsub hz)

/-- Theorem 3.3 with the infimum over all fixed decisions in hindsight. -/
theorem IsOGDRun.regret_le_log_best (run : IsOGDRun K T (ogdStrongRate α) x g)
    (hK : Convex ℝ K) (hα : 0 < α) (hT : 0 < T) (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hsub : ∀ t < T, ∀ z ∈ K,
      f t (x t) + inner ℝ (g t) (z - x t) + α / 2 * ‖z - x t‖ ^ 2 ≤ f t z) :
    (∑ t ∈ range T, f t (x t)) - (⨅ z : K, ∑ t ∈ range T, f t z.val) ≤
      G ^ 2 / (2 * α) * (1 + Real.log T) :=
  regret_best_of_forall run.start (fun _ hz => run.regret_le_log hK hα hT hg hsub hz)

end LeanOCO.Chapter03
