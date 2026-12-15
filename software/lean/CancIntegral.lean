import CancWeight
import CancDivide

/-!
# Integral estimate for the change of slope

The signed gap and variance constraints control a weighted integral
of the absolute change. The weight is the distance to the nearest
of the two endpoints and the switching rank.
-/

noncomputable section
open MeasureTheory Set Gram

namespace Canc

private theorem ranks_lt_one : ∀ᵐ t ∂μ, t ∈ Ico (0 : ℝ) 1 := by
  have hr : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hn : ∀ᵐ t ∂μ, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hr, hn] with t ht h
  exact ⟨ht.1.le, ht.2.lt_of_ne h⟩

theorem gap_integrable {f : ℝ → ℝ} (hf : Integrable f μ) (m : ℝ) :
    Integrable (fun t => gapWeight m t * f t) μ := by
  have hg : Measurable (gapWeight m) :=
    Measurable.ite measurableSet_Iio measurable_id.neg (measurable_const.sub measurable_id)
  refine hf.bdd_mul' (c := 1) hg.aestronglyMeasurable ?_
  filter_upwards [ranks_lt_one] with t ht
  rw [Real.norm_eq_abs, gapWeight]
  split
  · rw [abs_neg, abs_of_nonneg ht.1]
    exact ht.2.le
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.2.le)]
    exact sub_le_self _ ht.1

/-- The loss from an allowed variance error is at most e/m because
the divided potential at the switch is at least A times m. -/
theorem weighted_error {S f : ℝ → ℝ} {A B m τ e δ : ℝ}
    (hf : Integrable f μ) (hS : Integrable S μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (hτ : τ < 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ f t) ∧ (m ≤ t → t ≤ τ → f t ≤ 0))
    (he : 0 ≤ e) (hv : |∫ t, pot S t * f t ∂μ| ≤ A * e)
    (hd : -(∫ t, gapWeight m t * f t ∂μ) ≤ δ) :
    A/B * (1-τ) / 2 * error τ f ≤ δ + e/m := by
  have hB := hA.le.trans hab
  have hs : τ ∈ Ico (0 : ℝ) 1 := ⟨hm.le.trans hmτ, hτ⟩
  have bounds := adj_bounds hA hS lo hi hs
  have hmin := (mul_le_mul_of_nonneg_left hmτ hA.le).trans bounds.1
  have hD := (mul_pos hA hm).trans_le hmin
  have hmax := bounds.2.trans (mul_le_of_le_one_right hB hτ.le)
  have iV := test_integrable hf hB (pot_zero S)
    (fun _ ht _ hu => pot_lip hA hS lo hi ht hu)
  have ig := gap_integrable hf m
  have hvar : (∫ t, pot S t * f t ∂μ) / adj S τ ≤ e/m := by
    rw [div_le_div_iff₀ hD hm]
    calc
      _ ≤ A*e*m := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hv) hm.le
      _ = e * (A*m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin he
  calc
    _ ≤ (∫ t, pot S t * f t ∂μ) / adj S τ - ∫ t, gapWeight m t * f t ∂μ := by
      rw [error, ← integral_const_mul, ← integral_div, ← integral_sub (iV.div_const _) ig]
      refine integral_mono_ae ((near_integrable hf τ).const_mul _)
        ((iV.div_const _).sub' ig) ?_
      filter_upwards [ranks_lt_one, hsign] with t ht h
      have hn := (pot_bounds hA hS lo hi (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1, ht.2.le⟩)).1
      have hpot := (mul_nonneg (mul_nonneg hA.le ht.1) (sub_nonneg.mpr ht.2.le)).trans hn
      exact weight_point hA hab hm hmτ hτ ht hD hmax hpot
        (fun _ h' => adj_lower hA hS lo ht hs h') (adj_lower hA hS lo hs ht) h.1 h.2
    _ ≤ _ := by linarith only [hd, hvar]

end Canc
