import CancEndpoint
import CancBranch
import CancMass
import CancRange

/-!
# Joint upper estimates for a normalized slope difference

The two endpoint tests apply throughout the variance range. When the
switch is strictly below rank one, the additional weighted estimate
and cancellation provide a second bound. The last conclusion controls
the fourth power of the centered quantile distance.
-/

noncomputable section
open MeasureTheory Set Gram

namespace Canc

theorem error_le_edge {f : ℝ → ℝ} (hf : Integrable f μ) (τ : ℝ) :
    error τ f ≤ edge f := by
  refine integral_mono (near_integrable hf τ) (edge_integrable hf) ?_
  intro t
  exact mul_le_mul_of_nonneg_right
    (min_le_min_left t (min_le_right |t-τ| (1-t))) (abs_nonneg _)

/-- Interpolate the first moment of a centered primitive with the
uniform bound supplied by the total mass of its derivative. -/
theorem changeQ_fourth {f : ℝ → ℝ} {X Y : ℝ} (hf : Integrable f μ)
    (hmass : (∫ t, |f t| ∂μ)^2 ≤ 16 * X)
    (hl1 : (∫ x, |changeQ f x| ∂μ) ≤ Y) :
    (∫ x, (changeQ f x)^2 ∂μ)^2 ≤ 16 * X * Y^2 := by
  have h₀ : 0 ≤ (∫ x, (changeQ f x)^2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  have h₁ : (∫ x, (changeQ f x)^2 ∂μ) ≤ (∫ t, |f t| ∂μ) * Y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl1
      (show 0 ≤ (∫ t, |f t| ∂μ) from integral_nonneg fun _ => abs_nonneg _))
    rw [← integral_const_mul]
    refine integral_mono (integrable_changeQ_sq hf)
      ((integrable_changeQ hf).abs.const_mul _) ?_
    intro x
    have h := changeQ_bound hf x
    rw [Real.norm_eq_abs] at h
    simpa only [← sq, sq_abs] using mul_le_mul_of_nonneg_right h (abs_nonneg (changeQ f x))
  refine (pow_le_pow_left₀ h₀ h₁ 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hmass (sq_nonneg _)

/-- Joint estimates for the normalized slope mass, the absolute first
moment and the squared second moment of the centered change. The case
τ = 1 uses only endpoint estimates. -/
theorem joint_upper {g h : ℝ → ℝ} {A B m τ e δ : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |g t - h t| ≤ 1)
    (he : 0 ≤ e) (hv : |energy g - energy h| ≤ A * e) (hd : deficit m g h ≤ δ) :
    let J₀ := min (δ + (1-τ)^2) (B/A * (τ-m) + 2*e)
    let X := if τ < 1 then min J₀ ((δ + e/m) / (A/B * (1-τ) / 2)) else J₀
    let Y := if τ < 1 then
      min (2*J₀) ((2 + 2*B/A) * ((δ + e/m) / (A/B * (1-τ) / 2)) + 2*e)
      else 2*J₀
    (∫ t, |g t - h t| ∂μ)^2 ≤ 16*X ∧
    (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤ Y ∧
    (∫ x, (changeQ g x - changeQ h x)^2 ∂μ)^2 ≤ 16*X*Y^2 := by
  intro J₀ X Y
  have hf := hg.sub' hh
  have hv' : |∫ t, pot (fun s => g s + h s) t * (g t - h t) ∂μ| ≤ A * e := by
    rw [variance_identity hg hh]
    exact hv
  have hed : edge (fun t => g t - h t) ≤ J₀ :=
    le_min (edge_gap hf hm hmτ ht hsign hlimit hd)
      (range_edge hf (hg.add'' hh) hA hab lo hi hm hmτ ht hsign hlimit hv')
  have hex : error τ (fun t => g t - h t) ≤ X := by
    have h₀ := (error_le_edge hf τ).trans hed
    by_cases hτ : τ < 1
    · rw [show X = _ from if_pos hτ]
      exact le_min h₀ (switch_error hg hh hA hab lo hi hm hmτ hτ hsign he hv hd)
    · rw [show X = _ from if_neg hτ]
      exact h₀
  have hmass := (mass_bound16 hf hlimit).trans
    (mul_le_mul_of_nonneg_left hex (by norm_num : (0:ℝ) ≤ 16))
  have hl1 : (∫ x, |changeQ (fun t => g t - h t) x| ∂μ) ≤ Y := by
    have h₀ := (edge_l1 hf).trans (mul_le_mul_of_nonneg_left hed (by norm_num : (0:ℝ) ≤ 2))
    by_cases hτ : τ < 1
    · rw [show Y = _ from if_pos hτ]
      refine le_min h₀ ?_
      simp_rw [changeQ_sub hg hh]
      exact switch_bound hg hh hA hab lo hi hm hmτ hτ hsign he hv hd
    · rw [show Y = _ from if_neg hτ]
      exact h₀
  simp_rw [← changeQ_sub hg hh]
  exact ⟨hmass, hl1, changeQ_fourth hf hmass hl1⟩

end Canc
