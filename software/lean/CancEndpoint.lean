import CancIntegral
import CancVariance

/-!
# Estimates from the two endpoints

The distance to the nearer endpoint bounds the absolute first moment
of the centered change. The sign condition then reduces the error
to the gap budget and a triangular tail integral.
-/

noncomputable section
open MeasureTheory Set Gram

namespace Canc

def edge (f : ℝ → ℝ) := ∫ t, min t (1-t) * |f t| ∂μ

variable {f : ℝ → ℝ}

private theorem unit_rank : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem edge_integrable (hf : Integrable f μ) :
    Integrable (fun t => min t (1-t) * |f t|) μ := by
  have hc : Continuous (fun t : ℝ => min t (1-t)) :=
    continuous_id.min (continuous_const.sub continuous_id)
  refine hf.abs.bdd_mul' (c := 1) hc.aestronglyMeasurable ?_
  filter_upwards [unit_rank] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht.1.le (sub_nonneg.mpr ht.2))]
  exact (min_le_left _ _).trans ht.2

/-- A centered step at rank t has absolute first moment at most
twice the distance from t to the nearer endpoint. -/
theorem edge_l1 (hf : Integrable f μ) : (∫ x, |changeQ f x| ∂μ) ≤ 2 * edge f := by
  obtain ⟨u, hu, hb, heq⟩ := changeQ_dual hf
  have hi := test_integrable hf (by norm_num : (0 : ℝ) ≤ 2) (dual_zero u)
    (fun _ ht _ hs => dual_lip hu hb ht hs)
  rw [heq, edge, ← integral_const_mul]
  refine integral_mono_ae hi ((edge_integrable hf).const_mul 2) ?_
  filter_upwards [unit_rank] with t ht
  have hw : t * (1-t) ≤ min t (1-t) :=
    le_min (mul_le_of_le_one_right ht.1.le (sub_le_self 1 ht.1.le))
      (mul_le_of_le_one_left (sub_nonneg.mpr ht.2) ht.2)
  have hd := dual_bound hu hb (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2⟩)
  change dual u t * f t ≤ 2 * (min t (1-t) * |f t|)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hd.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hw (by norm_num)))
    (abs_nonneg _)

private theorem tail_cont : Continuous (fun t : ℝ => 2 * (1-t)) :=
  continuous_const.mul (continuous_const.sub continuous_id)

private theorem tail_area {τ : ℝ} (ht0 : 0 ≤ τ) (ht : τ ≤ 1) :
    (∫ t, (Ioc τ 1).indicator (fun s => 2 * (1-s)) t ∂μ) = (1-τ)^2 := by
  rw [integral_indicator measurableSet_Ioc, μ,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left ht0),
    ← intervalIntegral.integral_of_le ht]
  calc
    _ = (2*1 - 1^2) - (2*τ - τ^2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2*t - t^2) ?_
        (tail_cont.intervalIntegrable τ 1)
      intro t _
      convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub (hasDerivAt_pow 2 t) using 1
      norm_num
      ring
    _ = _ := by ring

/-- Only the tail after the switch can contribute with the wrong sign.
Its cost is at most the integral of twice the remaining tail length. -/
theorem edge_gap {m τ δ : ℝ} (hf : Integrable f μ) (hm : 0 < m) (hmτ : m ≤ τ)
    (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ f t) ∧ (m ≤ t → t ≤ τ → f t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |f t| ≤ 1) (hd : -(∫ t, gapWeight m t * f t ∂μ) ≤ δ) :
    edge f ≤ δ + (1-τ)^2 := by
  have it : Integrable (fun t : ℝ => 2 * (1-t)) μ := tail_cont.integrableOn_Ioc
  have h : edge f + (∫ t, gapWeight m t * f t ∂μ) ≤ (1-τ)^2 := by
    rw [edge, ← integral_add (edge_integrable hf) (gap_integrable hf m),
      ← tail_area (hm.le.trans hmτ) ht]
    refine integral_mono_ae ((edge_integrable hf).add (gap_integrable hf m))
      (it.indicator measurableSet_Ioc) ?_
    filter_upwards [unit_rank, hsign, hlimit] with t hr hs hb
    simp only [gapWeight, indicator, mem_Ioc, hr.2, and_true]
    have hl := mul_le_mul_of_nonneg_right (min_le_left t (1-t)) (abs_nonneg (f t))
    have hu := mul_le_mul_of_nonneg_right (min_le_right t (1-t)) (abs_nonneg (f t))
    rcases lt_or_ge t m with hleft | hleft
    · have hn := not_lt.mpr (hleft.le.trans hmτ)
      rw [if_pos hleft, if_neg hn]
      rw [abs_of_nonneg (hs.1 (Or.inl hleft))] at hl ⊢
      linarith only [hl]
    rw [if_neg (not_lt.mpr hleft)]
    rcases le_or_gt t τ with hright | hright
    · rw [if_neg (not_lt.mpr hright)]
      rw [abs_of_nonpos (hs.2 hleft hright)] at hu ⊢
      linarith only [hu]
    · rw [if_pos hright]
      rw [abs_of_nonneg (hs.1 (Or.inr hright))] at hu hb ⊢
      linarith only [hu, mul_le_of_le_one_right (sub_nonneg.mpr hr.2) hb]
  linarith only [h, hd]

end Canc
