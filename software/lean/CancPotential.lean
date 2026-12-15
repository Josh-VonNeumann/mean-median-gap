import Gram
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-!
# Bounds on the variance potential

Each kernel increment over a positive rank difference lies between
the rank difference times -s and the rank difference times 1-s.
Integrating these two signed bounds gives the Lipschitz constant B.
-/

noncomputable section
open MeasureTheory Set Gram

namespace Canc

def pot (S : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s, (min t s - t*s) * S s ∂Gram.μ

variable {S : ℝ → ℝ} {A B t u : ℝ}

private theorem on_unit : ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hs => ⟨hs.1.le, hs.2⟩

theorem pot_zero (S : ℝ → ℝ) : pot S 0 = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [on_unit] with s hs
  rw [min_eq_left hs.1, zero_mul, sub_zero, zero_mul, Pi.zero_apply]

theorem pot_one (S : ℝ → ℝ) : pot S 1 = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [on_unit] with s hs
  rw [min_eq_right hs.2, one_mul, sub_self, zero_mul, Pi.zero_apply]

private theorem kcont (t : ℝ) : Continuous (fun s : ℝ => min t s - t*s) :=
  (continuous_const.min continuous_id).sub (continuous_const.mul continuous_id)

private theorem kpos {s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ min t s - t*s :=
  sub_nonneg.mpr (le_min (mul_le_of_le_one_right ht.1 hs.2)
    (mul_le_of_le_one_left hs.1 ht.2))

theorem pot_integrable (hS : Integrable S μ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun s => (min t s - t*s) * S s) μ := by
  refine hS.bdd_mul' (kcont t).aestronglyMeasurable (c := 1) ?_
  filter_upwards [on_unit] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (kpos ht hs)]
  exact (sub_le_self _ (mul_nonneg ht.1 hs.1)).trans ((min_le_left _ _).trans ht.2)

private theorem int_affine {f : ℝ → ℝ} {l r : ℝ} (hf : Continuous f) (hlr : l ≤ r)
    (a b : ℝ) (h : ∀ x ∈ Icc l r, f x = a*x + b) :
    (∫ x in l..r, f x) = (a/2 * r^2 + b*r) - (a/2 * l^2 + b*l) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => a/2 * x^2 + b*x) ?_
    (hf.intervalIntegrable l r)
  intro x hx
  rw [uIcc_of_le hlr] at hx
  rw [h x hx]
  convert (((hasDerivAt_pow 2 x).const_mul (a/2)).add
    ((hasDerivAt_id' x).const_mul b)) using 1
  norm_num
  ring

theorem pot_const (a : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    pot (fun _ => 2*a) t = a*t*(1-t) := by
  have hc : Continuous (fun s : ℝ => (min t s - t*s) * (2*a)) :=
    (kcont t).mul continuous_const
  rw [pot, μ, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
      (hc.intervalIntegrable t 1)]
  rw [int_affine hc ht.1 (2*a*(1-t)) 0 (by
      intro x hx
      rw [min_eq_right hx.2]
      ring),
    int_affine hc ht.2 (-2*a*t) (2*a*t) (by
      intro x hx
      rw [min_eq_left hx.1]
      ring)]
  ring

theorem pot_bounds (_hA : 0 < A) (hS : Integrable S μ)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    A*t*(1-t) ≤ pot S t ∧ pot S t ≤ B*t*(1-t) := by
  rw [← pot_const A ht, ← pot_const B ht]
  constructor
  · refine integral_mono_ae (pot_integrable (integrable_const _) ht)
      (pot_integrable hS ht) ?_
    filter_upwards [on_unit, lo] with s hs hs'
    exact mul_le_mul_of_nonneg_left hs' (kpos ht hs)
  · refine integral_mono_ae (pot_integrable hS ht)
      (pot_integrable (integrable_const _) ht) ?_
    filter_upwards [on_unit, hi] with s hs hs'
    exact mul_le_mul_of_nonneg_left hs' (kpos ht hs)

private theorem affine_unit (a b : ℝ) :
    (∫ s, a*s+b ∂μ) = a/2+b := by
  have hc : Continuous (fun s => a*s+b) :=
    (continuous_const.mul continuous_id).add continuous_const
  rw [μ, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    int_affine hc zero_le_one a b (fun _ _ => rfl)]
  ring

private theorem affine_int (a b : ℝ) : Integrable (fun s => a*s+b) μ :=
  (show Continuous (fun s => a*s+b) from
    (continuous_const.mul continuous_id).add continuous_const).integrableOn_Ioc

private theorem lip_ordered (hA : 0 < A) (hS : Integrable S μ)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (hut : u ≤ t) :
    |pot S t - pot S u| ≤ B*|t-u| := by
  have hi' := (pot_integrable hS ht).sub' (pot_integrable hS hu)
  rw [abs_of_nonneg (sub_nonneg.mpr hut), pot, pot,
    ← integral_sub (pot_integrable hS ht) (pot_integrable hS hu)]
  apply abs_le.mpr
  constructor
  · calc
      -(B * (t-u)) = ∫ s, (-(2*B*(t-u)))*s + 0 ∂μ := by rw [affine_unit]; ring
      _ ≤ _ := by
        refine integral_mono_ae (affine_int _ _) hi' ?_
        filter_upwards [on_unit, lo, hi] with s hs h₁ h₂
        have h₃ := mul_le_mul_of_nonneg_right (min_le_min_right s hut)
          ((mul_pos (by norm_num : (0:ℝ) < 2) hA).le.trans h₁)
        have h₄ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sub_nonneg.mpr hut) hs.1)
        linarith only [h₃,h₄]
  · calc
      _ ≤ ∫ s, (-(2*B*(t-u)))*s + 2*B*(t-u) ∂μ := by
        refine integral_mono_ae hi' (affine_int _ _) ?_
        filter_upwards [on_unit, lo, hi] with s hs h₁ h₂
        have hd : min t s - min u s ≤ t-u := by
          simp only [min_def]
          split_ifs <;> linarith
        have h₃ := mul_le_mul_of_nonneg_right hd
          ((mul_pos (by norm_num : (0:ℝ) < 2) hA).le.trans h₁)
        have h₄ := mul_le_mul_of_nonneg_right h₂
          (mul_nonneg (sub_nonneg.mpr hut) (sub_nonneg.mpr hs.2))
        linarith only [h₃,h₄]
      _ = B * (t-u) := by rw [affine_unit]; ring

theorem pot_lip (hA : 0 < A) (hS : Integrable S μ)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    |pot S t - pot S u| ≤ B*|t-u| := by
  rcases le_total u t with h | h
  · exact lip_ordered hA hS lo hi ht hu h
  · rw [abs_sub_comm, abs_sub_comm t u]
    exact lip_ordered hA hS lo hi hu ht h

end Canc
