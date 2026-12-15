import Prescribed
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The centered quantile cone

An increasing centered step at rank t has covariance x(1-y) with a step
at the other rank when x ≤ y are the ordered ranks. We build the closed
positive cone of these steps by addition, scaling and sequential limits.
The abstract kernel proof applies to the actual L² realization in Gram.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace

namespace RankCone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Kernel (k : ℝ → E) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → ⟪k x, k y⟫_ℝ = x * (1-y)

inductive Inc (k : ℝ → E) : E → Prop
| step (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) : Inc k (k x)
| sum {f g : E} : Inc k f → Inc k g → Inc k (f + g)
| scale {f : E} (a : ℝ) : 0 ≤ a → Inc k f → Inc k (a • f)
| lim {u : ℕ → E} {f : E} : (∀ n, Inc k (u n)) → Tendsto u atTop (𝓝 f) → Inc k f

variable {k : ℝ → E} {f h g : E}

/-- Testing the steps suffices for all increasing directions. -/
theorem test (hf : Inc k f)
    (order : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ⟪k t, h⟫_ℝ ≤ ⟪k t, g⟫_ℝ) :
    ⟪f,h⟫_ℝ ≤ ⟪f,g⟫_ℝ := by
  induction hf with
  | step x hx hy => exact order x hx hy
  | sum _ _ ha hb =>
    rw [inner_add_left, inner_add_left]
    exact add_le_add ha hb
  | scale a ha _ ih =>
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left ih ha
  | @lim u f _ hu ih =>
    exact le_of_tendsto_of_tendsto' (hu.inner tendsto_const_nhds)
      (hu.inner tendsto_const_nhds) ih

theorem kernel_bounds (K : Kernel k) {x y : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ ⟪k x, k y⟫_ℝ ∧ ⟪k x, k y⟫_ℝ ≤ y := by
  rcases le_total x y with hxy | hyx
  · rw [K x y hx hxy hy']
    exact ⟨mul_nonneg hx (sub_nonneg.mpr hy'), by nlinarith [mul_nonneg hx hy]⟩
  · rw [real_inner_comm, K y x hy hyx hx']
    exact ⟨mul_nonneg hy (sub_nonneg.mpr hx'), by nlinarith [mul_nonneg hx hy]⟩

def rank (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1)^2 + 1)
def factor (n : ℕ) : ℝ := (((n : ℝ) + 1)^2 + 1) / ((n : ℝ) + 1)
def spike (k : ℝ → E) (n : ℕ) : E := factor n • k (rank n)

theorem rank_mem (n : ℕ) : 0 ≤ rank n ∧ rank n ≤ 1 := by
  unfold rank
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ((n:ℝ)+1)])⟩

theorem spike_inc (k : ℝ → E) (n : ℕ) : Inc k (spike k n) :=
  .scale _ (by unfold factor; positivity) (.step _ (rank_mem n).1 (rank_mem n).2)

theorem spike_unit (K : Kernel k) (n : ℕ) : ‖spike k n‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, spike, real_inner_smul_left, real_inner_smul_right,
      K _ _ (rank_mem n).1 le_rfl (rank_mem n).2]
  unfold rank factor
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  have j : ((n:ℝ)+1)^2+1 ≠ 0 := by positivity
  field_simp
  ring

theorem spike_test (K : Kernel k) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Tendsto (fun n => ⟪k x, spike k n⟫_ℝ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
  · intro n
    change 0 ≤ ⟪k x, spike k n⟫_ℝ
    rw [spike, real_inner_smul_right]
    exact mul_nonneg (by unfold factor; positivity)
      (kernel_bounds K hx hx' (rank_mem n).1 (rank_mem n).2).1
  · intro n
    change ⟪k x, spike k n⟫_ℝ ≤ 1 / ((n:ℝ)+1)
    rw [spike, real_inner_smul_right]
    refine (mul_le_mul_of_nonneg_left
      (kernel_bounds K hx hx' (rank_mem n).1 (rank_mem n).2).2
      (show 0 ≤ factor n by unfold factor; positivity)).trans ?_
    apply le_of_eq
    unfold factor rank
    have j : ((n:ℝ)+1)^2+1 ≠ 0 := by positivity
    field_simp
    ring

/-- Vanishing against every centered quantile in the cone, including
unbounded L² limits of increasing step functions. -/
theorem spike_limit (K : Kernel k) (hf : Inc k f) :
    Tendsto (fun n => ⟪f, spike k n⟫_ℝ) atTop (𝓝 0) := by
  induction hf with
  | step x hx hy => exact spike_test K x hx hy
  | sum _ _ ha hb => simpa only [inner_add_left, add_zero] using ha.add hb
  | scale a ha _ ih =>
    simpa only [real_inner_smul_left, mul_zero] using
      (tendsto_const_nhds (x := a)).mul ih
  | @lim u f _ hu ih =>
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp hu (ε/2) (half_pos hε)).exists
    rw [dist_eq_norm] at hi
    filter_upwards [Metric.tendsto_nhds.mp (ih i) (ε/2) (half_pos hε)] with n hn
    have h1 := abs_real_inner_le_norm (u i - f) (spike k n)
    rw [spike_unit K, mul_one, inner_sub_left, abs_sub_comm] at h1
    rw [Real.dist_eq, sub_zero] at hn ⊢
    rw [abs_lt] at hn ⊢
    have h2 := abs_le.mp h1
    constructor <;> linarith only [hi, h2.1, h2.2, hn.1, hn.2]

end RankCone
