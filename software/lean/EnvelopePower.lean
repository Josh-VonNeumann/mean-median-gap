import CommonMoment
import Endpoints

/-!
# Sharp moment inequality for a common upper increment constraint

The statement is for monotone centered rank representatives in real L².
There is no bounded-support assumption. Only the p-th moment of the
upper envelope is required. All moment and interpolation estimates are
derived here from these data.
-/
noncomputable section
open MeasureTheory Gram
open scoped InnerProductSpace

namespace Sharp
variable {f g H : E} {δ p : ℝ}

/-- The residual estimate uses the exact, common second moment. -/
theorem residual_distance (hg : Increasing g) (hc : Centered g)
    (ig : Increasing (H-g)) (hv : ‖g‖ ^ 2 = ‖f‖ ^ 2) :
    ‖f-g‖ ^ 2 / 2 ≤ ⟪g,H-f⟫_ℝ := by
  have h := assoc (Y := ⇑(H-g)) (U := ⇑g) ig hg (int_one _) (int_one _) (int_mul _ _)
  unfold Centered at hc
  rw [hc, mul_zero, ← inner_as_integral, inner_sub_left, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, inner_sub_right, real_inner_comm H g, real_inner_comm f g]
  linarith only [h,hv]

theorem residual_bound (hp : 2 < p) (hf : Increasing f) (hc : Centered f)
    (hg : Increasing g) (hcg : Centered g) (hv : ‖g‖ ^ 2 = ‖f‖ ^ 2)
    (hH : Centered H) (iu : Increasing (H-f)) (ig : Increasing (H-g))
    (hm : FiniteMoment H p) :
    ‖f-g‖ ^ 2 / 2 ≤ (mass (H-f)) ^ ((p-2)/(p-1)) * (moment H p) ^ (1/(p-1)) := by
  have hg' : FiniteMoment (g + (H-g)) p := by rwa [add_sub_cancel]
  have hf' : FiniteMoment (H-f + f) p := by rwa [sub_add_cancel]
  have mg : moment g p ≤ moment H p := by
    simpa only [add_sub_cancel] using component_bound hp hg hcg ig (centered_sub hH hcg) hg'
  have mu : moment (H-f) p ≤ moment H p := by
    simpa only [sub_add_cancel] using component_bound hp iu (centered_sub hH hc) hf hc hf'
  exact (residual_distance hg hcg ig hv).trans
    (mixed_distance hp (part_integrable hp hg ig hg') (part_integrable hp iu hf hf') mg mu)

/-- Finite-p common-envelope estimate, with Bᵖ written as an integral.
The orientation of the one-sided comparison is part of Gram.comparison. -/
theorem envelope_finite (hp : 2 < p) (hd : 0 ≤ δ)
    (hf : Increasing f) (hc : Centered f) (hg : g ∈ comparison f δ)
    (hv : ‖g‖ ^ 2 = ‖f‖ ^ 2) (hH : Centered H)
    (iu : Increasing (H-f)) (ig : Increasing (H-g)) (hm : FiniteMoment H p) :
    ‖f-g‖ ^ 2 ≤ 2 * δ ^ ((p-2)/(p-1)) * (moment H p) ^ (1/(p-1)) := by
  have mb := moment_nn H p
  rcases hd.eq_or_lt with hd | hd
  · subst δ
    exact (score_zero hf hc hg hv).trans (by positivity)
  rw [mul_assoc]
  apply (div_le_iff₀' (show (0:ℝ)<2 by norm_num)).mp
  rcases le_total δ (p * (mass (H-f) / 2)) with hsmall | hlarge
  · have hm' : FiniteMoment (f + (H-f)) p := by rwa [add_sub_cancel]
    have hq := quantitative_moment hp hf hc iu (centered_sub hH hc) hm'
    rw [add_sub_cancel] at hq
    have hpos : 0 ≤ ∫ x, pospow f p x ∂μ :=
      integral_nonneg fun x => Real.rpow_nonneg (le_max_right _ _) _
    obtain ⟨b,hb⟩ := cutoff_exists f hc hd
    exact (score_le hf hc hg hv hb).trans
      (weighted_score hp hd.le hb (part_integrable hp hf iu hm') (threshold_le hc hb)
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall hpos)).trans hq))
  · have hmδ : mass (H-f) ≤ δ := by
      nlinarith only [hlarge, mul_nonneg (sub_nonneg.mpr hp.le) (mass_nn (H-f))]
    have he : 0 ≤ (p-2)/(p-1) := div_nonneg (by linarith) (by linarith)
    exact (residual_bound hp hf hc hg.1 hg.2.1 hv hH iu ig hm).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mass_nn _) hmδ he)
        (Real.rpow_nonneg mb _))

end Sharp
