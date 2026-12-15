import Gram

/-!
# Testing a centered step against a bounded function

The dual test is small at both endpoints. Its variation is controlled
uniformly by the distance between the two ranks.
-/

noncomputable section
open MeasureTheory Set

namespace Canc

/-- The centered indicator of the ranks above t. -/
def step (t x : ℝ) : ℝ := (if t < x then 1 else 0) - (1-t)

/-- The rank function obtained by testing each step against u. -/
def dual (u : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, step t x * u x ∂Gram.μ

private theorem interior : ∀ᵐ x ∂Gram.μ, x ∈ Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem dual_zero (u : ℝ → ℝ) : dual u 0 = 0 := by
  unfold dual
  refine integral_eq_zero_of_ae ?_
  filter_upwards [interior] with x hx
  simp [step, hx.1]

theorem dual_one (u : ℝ → ℝ) : dual u 1 = 0 := by
  unfold dual
  refine integral_eq_zero_of_ae ?_
  filter_upwards [interior] with x hx
  simp [step, not_lt.mpr hx.2]

variable {u : ℝ → ℝ}

private theorem interval_bound (hu : ∀ᵐ x ∂Gram.μ, |u x| ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∫ x in Ioc a b, u x ∂Gram.μ| ≤ b - a := by
  have hbnd : ∀ᵐ x ∂Gram.μ, ‖u x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hu
  have h := norm_setIntegral_le_of_norm_le_const_ae
    (measure_lt_top Gram.μ (Ioc a b)) (ae_restrict_of_ae hbnd)
  rwa [Real.norm_eq_abs, one_mul, measureReal_def,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hb),
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h

private theorem split_tail (iu : Integrable u Gram.μ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in Ioc a 1, u x ∂Gram.μ) =
      (∫ x in Ioc a b, u x ∂Gram.μ) + ∫ x in Ioc b 1, u x ∂Gram.μ := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hb,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc iu.integrableOn
      iu.integrableOn]

private theorem dual_eq (iu : Integrable u Gram.μ) (t : ℝ) :
    dual u t = (∫ x in Ioc t 1, u x ∂Gram.μ) - (1 - t) * ∫ x in Ioc 0 1, u x ∂Gram.μ := by
  have he : (∫ x in Ioc 0 1, u x ∂Gram.μ) = ∫ x, u x ∂Gram.μ :=
    setIntegral_eq_integral_of_ae_compl_eq_zero
      (interior.mono fun _ hx hn => (hn hx).elim)
  rw [he, ← integral_indicator measurableSet_Ioc, ← integral_const_mul,
    ← integral_sub (iu.indicator measurableSet_Ioc) (iu.const_mul _)]
  apply integral_congr_ae
  filter_upwards [interior] with x hx
  simp only [step, sub_mul, indicator, mem_Ioc, hx.2, and_true]
  split <;> simp

private theorem abs_diff (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

/-- Splitting at t gives a factor of the length of each side. -/
theorem dual_bound (iu : Integrable u Gram.μ) (hu : ∀ᵐ x ∂Gram.μ, |u x| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |dual u t| ≤ 2 * t * (1 - t) := by
  have hlo := interval_bound hu le_rfl ht.1 ht.2
  rw [sub_zero] at hlo
  have hhi := interval_bound hu ht.1 ht.2 le_rfl
  have h := sub_nonneg.mpr ht.2
  calc
    _ = |t * (∫ x in Ioc t 1, u x ∂Gram.μ) - (1 - t) * ∫ x in Ioc 0 t, u x ∂Gram.μ| := by
      rw [dual_eq iu, split_tail iu ht.1 ht.2]
      congr 1
      ring
    _ ≤ _ := abs_diff _ _
    _ ≤ t * (1 - t) + (1 - t) * t := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg h]
      exact add_le_add (mul_le_mul_of_nonneg_left hhi ht.1) (mul_le_mul_of_nonneg_left hlo h)
    _ = _ := by ring

private theorem dual_lip_ordered (iu : Integrable u Gram.μ) (hu : ∀ᵐ x ∂Gram.μ, |u x| ≤ 1)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |dual u t - dual u s| ≤ 2 * |t - s| := by
  have hmean := interval_bound hu le_rfl zero_le_one le_rfl
  rw [sub_zero] at hmean
  have h := sub_nonneg.mpr hst
  calc
    _ = |(t - s) * (∫ x in Ioc 0 1, u x ∂Gram.μ) - ∫ x in Ioc s t, u x ∂Gram.μ| := by
      rw [dual_eq iu, dual_eq iu, split_tail iu hst ht]
      congr 1
      ring
    _ ≤ _ := abs_diff _ _
    _ ≤ (t - s) * 1 + (t - s) := by
      rw [abs_mul, abs_of_nonneg h]
      exact add_le_add (mul_le_mul_of_nonneg_left hmean h) (interval_bound hu hs hst ht)
    _ = _ := by rw [abs_of_nonneg h]; ring

/-- Both the step indicator and its centering contribute at most the
distance between the two ranks. -/
theorem dual_lip (iu : Integrable u Gram.μ) (hu : ∀ᵐ x ∂Gram.μ, |u x| ≤ 1)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    |dual u t - dual u s| ≤ 2 * |t - s| := by
  rcases le_total s t with h | h
  · exact dual_lip_ordered iu hu hs.1 h ht.2
  · rw [abs_sub_comm, abs_sub_comm t s]
    exact dual_lip_ordered iu hu ht.1 h hs.2

end Canc
