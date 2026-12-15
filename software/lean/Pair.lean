import Cap

/-!
# A family of two centered steps with equal variances

The short upper step and the scaled median step give an explicit
comparison at tolerance e. Their sum serves as a common increasing bound
in the quantile increment order.
-/
noncomputable section
open MeasureTheory Gram Set Filter
open scoped InnerProductSpace

namespace Pair

def f (e : ℝ) : E := k (1 - e)
def g (e : ℝ) : E := (2 * Real.sqrt (e * (1 - e))) • k (1 / 2)
def H (e : ℝ) : E := f e + g e

theorem k_value (a : ℝ) :
    ∀ᵐ x ∂μ, k a x = (if a < x then (1 : ℝ) else 0) - (1 - a) := by
  have ha : ⇑(tail a) =ᵐ[μ] (Ioc a 1).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hz : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 → tail 0 x = 1 :=
    indicatorConstLp_coeFn_mem
  unfold k
  filter_upwards [ae_interior, ha, hz, Lp.coeFn_sub (tail a) ((1-a) • tail 0),
    Lp.coeFn_smul (1-a) (tail 0)] with x hx h₁ h₂ h₃ h₄
  simp only [h₃, Pi.sub_apply, h₄, Pi.smul_apply, smul_eq_mul, h₂ ⟨hx.1, hx.2.le⟩,
    mul_one, h₁, indicator, mem_Ioc, hx.2.le, and_true]

theorem k_inc (a : ℝ) : Increasing (k a) := by
  refine ⟨fun x => (if a < x then (1 : ℝ) else 0) - (1 - a), ?_, k_value a⟩
  intro x _ y _ hxy
  apply sub_le_sub_right
  split_ifs with hx hy
  · exact le_rfl
  · exact (hy (hx.trans_le hxy)).elim
  · exact zero_le_one
  · exact le_rfl

theorem f_inc (e : ℝ) : Increasing (f e) := k_inc _

theorem g_inc (e : ℝ) : Increasing (g e) := by
  let s := 2 * Real.sqrt (e * (1 - e))
  have hs : 0 ≤ s := by unfold s; positivity
  obtain ⟨q,hq,eq⟩ := k_inc (1/2)
  refine ⟨fun x => s * q x, fun _ hx _ hy h => mul_le_mul_of_nonneg_left (hq hx hy h) hs, ?_⟩
  change ⇑(s • k (1/2)) =ᵐ[μ] _
  filter_upwards [Lp.coeFn_smul s (k (1/2)), eq] with x h₁ h₂
  simp only [h₁, Pi.smul_apply, smul_eq_mul, h₂]

theorem H_inc (e : ℝ) : Increasing (H e) := by
  obtain ⟨p,hp,ep⟩ := f_inc e
  obtain ⟨q,hq,eq⟩ := g_inc e
  refine ⟨fun x => p x + q x, fun _ hx _ hy h => add_le_add (hp hx hy h) (hq hx hy h), ?_⟩
  unfold H
  filter_upwards [Lp.coeFn_add (f e) (g e), ep, eq] with x h₁ h₂ h₃
  simp only [h₁, Pi.add_apply, h₂, h₃]

theorem H_sub_f_inc (e : ℝ) : Increasing (H e - f e) := by
  rw [H, add_sub_cancel_left]
  exact g_inc e

theorem H_sub_g_inc (e : ℝ) : Increasing (H e - g e) := by
  rw [H, add_sub_cancel_right]
  exact f_inc e

theorem g_centered (e : ℝ) : Centered (g e) := by
  rw [Centered, ← inner_zero_test, g, real_inner_smul_right, inner_zero_test,
    mean_zero _ (by norm_num) (by norm_num), mul_zero]

variable {e : ℝ}

theorem f_centered (he : 0 ≤ e) (he' : e ≤ 1/2) : Centered (f e) :=
  mean_zero _ (by linarith) (by linarith)

theorem H_centered (he : 0 ≤ e) (he' : e ≤ 1/2) : Centered (H e) := by
  have hf := f_centered he he'
  have hg := g_centered e
  unfold Centered at *
  rw [H, ← inner_zero_test, inner_add_right, inner_zero_test, inner_zero_test, hf, hg, zero_add]

/-- The upper step alone costs at most the full tolerance in every tail.
The centered median step contributes a nonnegative integrated tail. -/
theorem g_mem (he : 0 ≤ e) (he' : e ≤ 1/2) : g e ∈ comparison (f e) e := by
  refine (mem_comparison_iff (f_centered he he')).mpr
    ⟨g_inc e, increasing_inc (g_inc e) (g_centered e), ?_⟩
  intro t ht ht'
  have h : ⟪k t, f e⟫_ℝ ≤ t * e := by
    unfold f
    rcases le_total t (1 - e) with h | h
    · rw [inner_k _ _ ht h (by linarith), sub_sub_cancel]
    · rw [real_inner_comm, inner_k _ _ (by linarith) h ht']
      linarith only [h]
  refine (sub_nonpos.mpr h).trans ?_
  rw [g, real_inner_smul_right]
  exact mul_nonneg (by positivity)
    (RankCone.kernel_bounds inner_k ht ht' (by norm_num) (by norm_num)).1

theorem f_sq (he : 0 ≤ e) (he' : e ≤ 1/2) : ‖f e‖ ^ 2 = e * (1 - e) := by
  have lo : 0 ≤ 1 - e := by linarith
  have hi : 1 - e ≤ 1 := by linarith
  rw [← real_inner_self_eq_norm_sq, f, inner_k _ _ lo le_rfl hi]
  ring

theorem g_sq (he : 0 ≤ e) (he' : e ≤ 1/2) : ‖g e‖ ^ 2 = e * (1 - e) := by
  have hs := Real.sq_sqrt (mul_nonneg he (show 0 ≤ 1 - e by linarith))
  rw [← real_inner_self_eq_norm_sq, g, real_inner_smul_left, real_inner_smul_right,
    inner_k (1/2) (1/2) (by norm_num) le_rfl (by norm_num)]
  linarith only [hs]

theorem same_variance (he : 0 ≤ e) (he' : e ≤ 1/2) : ‖g e‖ ^ 2 = ‖f e‖ ^ 2 :=
  (g_sq he he').trans (f_sq he he').symm

theorem fg_inner (he : 0 ≤ e) (he' : e ≤ 1/2) :
    ⟪f e, g e⟫_ℝ = e * Real.sqrt (e * (1 - e)) := by
  rw [f, g, real_inner_smul_right, real_inner_comm,
    inner_k (1/2) (1-e) (by norm_num) (by linarith) (by linarith)]
  ring

theorem score (he : 0 ≤ e) (he' : e ≤ 1/2) :
    ‖f e - g e‖ ^ 2 / 2 = e * (1 - e) - e * Real.sqrt (e * (1 - e)) := by
  rw [norm_sub_sq_real, f_sq he he', g_sq he he', fg_inner he he']
  ring

theorem H_sq (he : 0 ≤ e) (he' : e ≤ 1/2) :
    ‖H e‖ ^ 2 = 2 * e * (1 - e) + 2 * e * Real.sqrt (e * (1 - e)) := by
  rw [H, norm_add_sq_real, f_sq he he', g_sq he he', fg_inner he he']
  ring

end Pair
