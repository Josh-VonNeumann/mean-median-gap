import Cancellation
import CancVariance
import CancIntegral

/-!
# A joint bound from the variance and gap of two actual slopes

Use unscaled slopes. The score tolerance is δ and the variance tolerance is A e.
g and h need not each be nonnegative to apply the estimate; in the application
they both have values in [A,B].
-/
noncomputable section
open MeasureTheory Set Gram
namespace Canc

def energy (g : ℝ → ℝ) := ∫ x, (changeQ g x)^2 ∂μ

def deficit (m : ℝ) (g h : ℝ → ℝ) :=
  -(∫ t, gapWeight m t * (g t - h t) ∂μ)

theorem energy_cancel {g h : ℝ → ℝ} {A B τ e : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (ht : τ ∈ Icc (0:ℝ) 1) (hv : |energy g - energy h| ≤ A * e) :
    (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤
      (2+2*B/A) * error τ (fun t => g t - h t) + 2*e := by
  have hv' : |∫ t, pot (fun s => g s + h s) t * (g t - h t) ∂μ| ≤ A * e := by
    rw [variance_identity hg hh]
    exact hv
  simp_rw [← changeQ_sub hg hh]
  exact cancellation (hg.sub hh) (hg.add hh) hA hab lo hi ht hv'

theorem switch_error {g h : ℝ → ℝ} {A B m τ e δ : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ < 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (he : 0 ≤ e) (hv : |energy g - energy h| ≤ A * e) (hd : deficit m g h ≤ δ) :
    error τ (fun t => g t - h t) ≤ (δ + e/m) / (A/B * (1-τ) / 2) := by
  have hv' : |∫ t, pot (fun s => g s + h s) t * (g t - h t) ∂μ| ≤ A * e := by
    rw [variance_identity hg hh]
    exact hv
  have bp := hA.trans_le hab
  have qp := sub_pos.mpr ht
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact weighted_error (hg.sub hh) (hg.add hh) hA hab lo hi hm hmτ ht hsign he hv' hd

theorem switch_bound {g h : ℝ → ℝ} {A B m τ e δ : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ < 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (he : 0 ≤ e) (hv : |energy g - energy h| ≤ A * e) (hd : deficit m g h ≤ δ) :
    (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤
      (2 + 2*B/A) * ((δ + e/m) / (A/B * (1-τ) / 2)) + 2*e := by
  have bp := hA.trans_le hab
  have ta : τ ∈ Icc (0:ℝ) 1 := ⟨hm.le.trans hmτ,ht.le⟩
  exact (energy_cancel hg hh hA hab lo hi ta hv).trans
    (add_le_add (mul_le_mul_of_nonneg_left (switch_error hg hh hA hab lo hi hm hmτ ht hsign he hv hd) (by positivity)) le_rfl)
end Canc
