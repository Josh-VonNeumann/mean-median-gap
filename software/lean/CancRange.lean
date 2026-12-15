import CancIntegral

/-!
# Endpoint weight from the switch interval

Only the interval from the median to the switch can contribute a negative
term to the variance test. Its length controls the correction needed
to bound the absolute change of slope.
-/

noncomputable section
open MeasureTheory Set Gram

namespace Canc

private theorem range_point {A B m τ t v x : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : A*t*(1-t) ≤ v ∧ v ≤ B*t*(1-t))
    (hs : (t < m ∨ τ < t → 0 ≤ x) ∧ (m ≤ t → t ≤ τ → x ≤ 0))
    (hx : |x| ≤ 1) :
    A/2 * (min t (1-t) * |x|) ≤ v*x + (Icc m τ).indicator (fun _ => B/2) t := by
  have hmin : min t (1-t) / 2 ≤ t*(1-t) := by
    rcases le_total t (1-t) with h | h
    · rw [min_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_left h ht.1]
    · rw [min_eq_right h]
      nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.2)]
  have hl : A/2 * min t (1-t) ≤ v := by
    linarith only [hv.1, mul_le_mul_of_nonneg_left hmin hA.le]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hl (abs_nonneg x)).trans ?_
  by_cases hin : t ∈ Icc m τ
  · rw [indicator_of_mem hin]
    have hu : v ≤ B/4 := by
      have h : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
      linarith only [hv.2, mul_le_mul_of_nonneg_left h hB]
    have he := mul_le_mul hu hx (abs_nonneg x) (by positivity)
    rw [abs_of_nonpos (hs.2 hin.1 hin.2)] at he ⊢
    linarith only [he]
  · have h : t < m ∨ τ < t := by
      by_contra! hn
      exact hin hn
    rw [indicator, if_neg hin, add_zero, abs_of_nonneg (hs.1 h)]

/-- Control of the distance-to-endpoint weight, including a switch at
rank one and a switch coinciding with the median. -/
theorem range_edge {S f : ℝ → ℝ} {A B m τ e : ℝ}
    (hf : Integrable f μ) (hS : Integrable S μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ f t) ∧ (m ≤ t → t ≤ τ → f t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |f t| ≤ 1) (hv : |∫ t, pot S t * f t ∂μ| ≤ A * e) :
    (∫ t, min t (1-t) * |f t| ∂μ) ≤ B/A * (τ-m) + 2*e := by
  have hB := hA.le.trans hab
  have ranks : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le, h.2⟩
  have iw : Integrable (fun t => min t (1-t) * |f t|) μ := by
    have hc : Continuous (fun t : ℝ => min t (1-t)) :=
      continuous_id.min (continuous_const.sub continuous_id)
    refine hf.abs.bdd_mul' (c := 1) hc.aestronglyMeasurable ?_
    filter_upwards [ranks] with t h
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min h.1 (sub_nonneg.mpr h.2))]
    exact (min_le_left _ _).trans h.2
  have ip := test_integrable hf hB (pot_zero S)
    (fun _ hx _ hy => pot_lip hA hS lo hi hx hy)
  have ii : Integrable ((Icc m τ).indicator (fun _ => B/2)) μ :=
    (integrable_const _).indicator measurableSet_Icc
  have hlen : (∫ t, (Icc m τ).indicator (fun _ => B/2) t ∂μ) = (τ-m)*(B/2) := by
    have sub : Icc m τ ⊆ Ioc (0 : ℝ) 1 :=
      fun _ h => ⟨hm.trans_le h.1, h.2.trans ht⟩
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, measureReal_def,
      Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left sub,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hmτ)]
  apply le_of_mul_le_mul_left _ (show 0 < A/2 by positivity)
  calc
    _ ≤ (∫ t, pot S t * f t ∂μ) + ∫ t, (Icc m τ).indicator (fun _ => B/2) t ∂μ := by
      rw [← integral_const_mul, ← integral_add ip ii]
      refine integral_mono_ae (iw.const_mul _) (ip.add ii) ?_
      filter_upwards [ranks, hsign, hlimit] with t h hs hx
      exact range_point hA hB h (pot_bounds hA hS lo hi h) hs hx
    _ ≤ A*e + (τ-m)*(B/2) := by
      rw [hlen]
      exact add_le_add_right ((le_abs_self _).trans hv) _
    _ = _ := by
      field_simp
      ring

end Canc
