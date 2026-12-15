import Cap
import Weighted
import Tangent
import Variation

/-!
# Weighted moment of a clipping excess

For a cutoff at least `-δ`, the excess is bounded by the positive part
plus `δ`. This supplies the integrable majorant in weighted Hölder.
-/

noncomputable section
open Gram MeasureTheory Filter

namespace Sharp

theorem pospow_int {f : E} {p : ℝ} (hp : 2 < p) (hf : FiniteMoment f p) :
    Integrable (pospow f p) μ := by
  have hm : AEStronglyMeasurable (pospow f p) μ :=
    ((int_one f).pos_part.aemeasurable.pow_const (p - 1)).aestronglyMeasurable
  refine (power_down hp hf).mono' hm (Eventually.of_forall fun x => ?_)
  rw [pospow, Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right (f x) 0) _)]
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _))
    (by linarith)

private theorem pospow_excess_le {f : E} {p b δ : ℝ} (hp : 2 < p)
    (hδ : 0 ≤ δ) (hk : -b ≤ δ) (x : ℝ) :
    pospow f p x * excess f b x ≤ |f x| ^ p + δ * pospow f p x := by
  have hu : 0 ≤ max (f x) 0 := le_max_right _ _
  have hw : excess f b x ≤ max (f x) 0 + δ := by
    unfold excess
    rw [sub_eq_add_neg]
    exact max_le (add_le_add (le_max_left _ _) hk) (add_nonneg hu hδ)
  refine (mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hu (p - 1))).trans ?_
  rw [mul_add, mul_comm _ δ]
  apply add_le_add_right
  have he : (max (f x) 0) ^ (p - 1) * max (f x) 0 = (max (f x) 0) ^ p := by
    simpa only [sub_add_cancel, Real.rpow_one] using
      (Real.rpow_add_of_nonneg hu (by linarith : 0 ≤ p - 1) zero_le_one).symm
  rw [he]
  exact Real.rpow_le_rpow hu (max_le (le_abs_self _) (abs_nonneg _)) (by linarith)

/-- The clipped score is bounded by the excess mass and the moment cap. -/
theorem weighted_score {f : E} {p b δ B0 : ℝ} (hp : 2 < p) (hδ : 0 ≤ δ)
    (hb : (∫ x, excess f b x ∂μ) = δ) (hf : FiniteMoment f p) (hk : -b ≤ δ)
    (hcap : moment f p + δ * (∫ x, pospow f p x ∂μ) ≤ B0) :
    (∫ x, f x * excess f b x ∂μ) ≤ δ ^ ((p - 2) / (p - 1)) * B0 ^ (1 / (p - 1)) := by
  have hw (x : ℝ) : 0 ≤ excess f b x := le_max_right _ _
  have hu : Integrable (fun x => max (f x) 0 * excess f b x) μ := by
    refine (int_clipped f b).pos_part.congr (Eventually.of_forall fun x => ?_)
    simp only [max_mul_of_nonneg _ _ (hw x), zero_mul]
  have hw' := int_excess f b
  have hp' := pospow_int hp hf
  have hn (x : ℝ) : 0 ≤ pospow f p x * excess f b x :=
    mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (hw x)
  have hle := pospow_excess_le (f := f) hp hδ hk
  unfold FiniteMoment at hf
  have hmaj : Integrable (fun x => |f x| ^ p + δ * pospow f p x) μ :=
    hf.add (hp'.const_mul δ)
  have hm : Integrable (fun x => pospow f p x * excess f b x) μ := by
    refine hmaj.mono' (hp'.aestronglyMeasurable.mul hw'.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hn x)]
    exact hle x
  have hB : (∫ x, pospow f p x * excess f b x ∂μ) ≤ B0 := by
    refine (integral_mono hm hmaj hle).trans ?_
    rw [integral_add hf (hp'.const_mul δ), integral_const_mul]
    exact hcap
  have hh := weighted_holder (u := fun x => max (f x) 0) hp
    (Eventually.of_forall fun _ => le_max_right _ _) (Eventually.of_forall hw) hu hw' hm
  rw [hb] at hh
  refine (integral_mono (int_clipped f b) hu
    (fun x => mul_le_mul_of_nonneg_right (le_max_left _ _) (hw x))).trans (hh.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg hn) hB (one_div_nonneg.mpr (by linarith)))
    (Real.rpow_nonneg hδ _)

end Sharp
