import CancProject

/-!
# Slope mass from distance to three ranks

The neighborhoods of the two endpoints contribute at most one radius
each. The remaining neighborhood contributes at most two radii. The
bound holds even when these intervals overlap.
-/

noncomputable section
open MeasureTheory Set Gram

namespace Canc

private def cover (τ r : ℝ) := Icc 0 r ∪ Icc (τ-r) (τ+r) ∪ Icc (1-r) 1

private theorem length_bound {a b : ℝ} (hab : a ≤ b) :
    μ.real (Icc a b) ≤ b-a := by
  rw [← Real.volume_real_Icc_of_le hab, measureReal_def, Measure.restrict_apply measurableSet_Icc]
  exact measureReal_mono inter_subset_left (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

private theorem cover_bound (τ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real (cover τ r) ≤ 4*r := by
  unfold cover
  refine (measureReal_union_le _ _).trans ?_
  have h₁ := length_bound hr
  have h₂ := length_bound (show τ-r ≤ τ+r by linarith)
  have h₃ := length_bound (show 1-r ≤ 1 by linarith)
  have h₄ := measureReal_union_le (μ := μ) (Icc 0 r) (Icc (τ-r) (τ+r))
  linarith only [h₁, h₂, h₃, h₄]

private theorem cover_test {f : ℝ → ℝ} (hf : Integrable f μ)
    (h : ∀ᵐ t ∂μ, |f t| ≤ 1) (τ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r * (∫ t, |f t| ∂μ) ≤ error τ f + 4*r*r := by
  have hm : MeasurableSet (cover τ r) :=
    (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc
  have hunit : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hi : (∫ t, r * |f t| ∂μ) ≤
      ∫ t, near τ t * |f t| + (cover τ r).indicator (fun _ => r) t ∂μ := by
    refine integral_mono_ae (hf.abs.const_mul r)
      ((near_integrable hf τ).add ((integrable_const r).indicator hm)) ?_
    filter_upwards [hunit, h] with t ht hb
    by_cases hx : t ∈ cover τ r
    · rw [indicator_of_mem hx]
      have hn : 0 ≤ near τ t :=
        le_min ht.1.le (le_min (abs_nonneg _) (sub_nonneg.mpr ht.2))
      exact (mul_le_of_le_one_right hr hb).trans
        (le_add_of_nonneg_left (mul_nonneg hn (abs_nonneg _)))
    · rw [indicator_of_not_mem hx, add_zero]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      refine le_min (le_of_not_ge fun h' => hx (Or.inl (Or.inl ⟨ht.1.le, h'⟩)))
        (le_min ?_ ?_)
      · refine le_of_not_ge fun h' => hx (Or.inl (Or.inr ?_))
        obtain ⟨ha,hb'⟩ := abs_le.mp h'
        exact ⟨by linarith only [ha], by linarith only [hb']⟩
      · exact le_of_not_ge fun h' => hx (Or.inr ⟨by linarith only [h'], ht.2⟩)
  rw [integral_const_mul, integral_add (near_integrable hf τ) ((integrable_const r).indicator hm),
    integral_indicator hm, setIntegral_const, smul_eq_mul] at hi
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (cover_bound τ hr) hr))

theorem mass_bound16 {f : ℝ → ℝ} {τ : ℝ} (hf : Integrable f μ)
    (h : ∀ᵐ t ∂μ, |f t| ≤ 1) :
    (∫ t, |f t| ∂μ)^2 ≤ 16 * error τ f := by
  have hm : 0 ≤ (∫ t, |f t| ∂μ) := integral_nonneg fun _ => abs_nonneg _
  have hh := cover_test hf h τ (div_nonneg hm (by norm_num : (0:ℝ) ≤ 8))
  linarith only [hh]

theorem mass_bound {f : ℝ → ℝ} {τ : ℝ} (hf : Integrable f μ)
    (h : ∀ᵐ t ∂μ, |f t| ≤ 1) :
    (∫ t, |f t| ∂μ)^2 ≤ 24 * error τ f := by
  linarith only [mass_bound16 (τ := τ) hf h, sq_nonneg (∫ t, |f t| ∂μ)]

end Canc
