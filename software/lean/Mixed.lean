import Cap
import Weighted

/-!
# Interpolation of a mixed inner product

Applying weighted Hölder to the absolute values keeps the first moment
of the second factor explicit.
-/

noncomputable section
open MeasureTheory Filter Gram
open scoped InnerProductSpace

namespace Sharp

theorem mixed_int {g u : E} {p : ℝ} (hp : 2 < p)
    (hg : FiniteMoment g p) (hu : FiniteMoment u p) :
    Integrable (fun x => |g x| ^ (p - 1) * |u x|) μ :=
  (mixed_estimate (u := fun x => |g x|) (w := fun x => |u x|) hp
    (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ => abs_nonneg _) hg hu
    (le_max_left (moment g p) (moment u p)) (le_max_right _ _)).1

theorem mixed_distance {g u : E} {p B0 : ℝ} (hp : 2 < p)
    (hg : FiniteMoment g p) (hu : FiniteMoment u p)
    (hgB : moment g p ≤ B0) (huB : moment u p ≤ B0) :
    ⟪g,u⟫_ℝ ≤ (mass u) ^ ((p - 2) / (p - 1)) * B0 ^ (1 / (p - 1)) := by
  have hg0 : ∀ᵐ x ∂μ, 0 ≤ |g x| := Eventually.of_forall fun _ => abs_nonneg _
  have hu0 : ∀ᵐ x ∂μ, 0 ≤ |u x| := Eventually.of_forall fun _ => abs_nonneg _
  obtain ⟨hm, hB⟩ := mixed_estimate (u := fun x => |g x|) (w := fun x => |u x|)
    hp hg0 hu0 hg hu hgB huB
  have hi : Integrable (fun x => |g x| * |u x|) μ := by
    simpa only [abs_mul] using (int_mul g u).abs
  have hle := weighted_holder (u := fun x => |g x|) (w := fun x => |u x|)
    hp hg0 hu0 hi (int_one u).abs hm
  rw [inner_as_integral]
  refine (integral_mono (int_mul g u) hi ?_).trans (hle.trans ?_)
  · intro x
    simpa only [abs_mul] using le_abs_self (g x * u x)
  · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ hB ?_)
      (Real.rpow_nonneg (integral_nonneg_of_ae hu0) _)
    · exact integral_nonneg fun x =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
    · exact (one_div_pos.mpr (show 0 < p - 1 by linarith)).le

end Sharp
