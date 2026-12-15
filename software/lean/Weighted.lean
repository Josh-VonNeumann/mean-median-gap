import ClipReal

/-!
# Weighted Hölder and mixed moments

The same form of Hölder controls the weighted first moment of a clipping
excess and mixed products of functions with a common moment bound.
-/

noncomputable section
open MeasureTheory Filter Gram

namespace Sharp

private theorem power_memLp {f : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : Integrable f μ) :
    MemLp (fun x => f x ^ a) (ENNReal.ofReal a⁻¹) μ := by
  have hmeas : AEStronglyMeasurable (fun x => f x ^ a) μ :=
    (hf.aemeasurable.pow_const a).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr (inv_pos.mpr ha)).ne'
    ENNReal.ofReal_ne_top]
  apply hf.congr
  filter_upwards [hf0] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx a),
    ENNReal.toReal_ofReal (inv_pos.mpr ha).le, Real.rpow_rpow_inv hx ha.ne']

/-- Hölder in the form for powers of two integrable, nonnegative functions. -/
private theorem holder_powers {f g : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x ^ a * g x ^ b) μ ∧
    (∫ x, f x ^ a * g x ^ b ∂μ) ≤ (∫ x, f x ∂μ) ^ a * (∫ x, g x ∂μ) ^ b := by
  have h := Real.HolderConjugate.inv_inv ha hb hab
  haveI := h.ennrealOfReal
  have hf' := power_memLp ha hf0 hf
  have hg' := power_memLp hb hg0 hg
  refine ⟨hf'.integrable_mul hg', ?_⟩
  have h₁ : ∀ᵐ x ∂μ, 0 ≤ f x ^ a := hf0.mono fun _ hx => Real.rpow_nonneg hx _
  have h₂ : ∀ᵐ x ∂μ, 0 ≤ g x ^ b := hg0.mono fun _ hx => Real.rpow_nonneg hx _
  have h₃ : (∫ x, (f x ^ a) ^ a⁻¹ ∂μ) = ∫ x, f x ∂μ :=
    integral_congr_ae (hf0.mono fun _ hx => Real.rpow_rpow_inv hx ha.ne')
  have h₄ : (∫ x, (g x ^ b) ^ b⁻¹ ∂μ) = ∫ x, g x ∂μ :=
    integral_congr_ae (hg0.mono fun _ hx => Real.rpow_rpow_inv hx hb.ne')
  have hle := integral_mul_le_Lp_mul_Lq_of_nonneg h h₁ h₂ hf' hg'
  rw [h₃, h₄, one_div, one_div, inv_inv, inv_inv] at hle
  exact hle

/-- Weighted Hölder, including weights with zero total mass. -/
theorem weighted_holder {u w : ℝ → ℝ} {p : ℝ} (hp : 2 < p)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hu : Integrable (fun x => u x * w x) μ) (hw : Integrable w μ)
    (hm : Integrable (fun x => u x ^ (p - 1) * w x) μ) :
    (∫ x, u x * w x ∂μ) ≤
      (∫ x, w x ∂μ) ^ ((p - 2) / (p - 1)) *
      (∫ x, u x ^ (p - 1) * w x ∂μ) ^ (1 / (p - 1)) := by
  have hp' : 0 < p - 1 := by linarith
  have ha := div_pos (sub_pos.mpr hp) hp'
  have hb := one_div_pos.mpr hp'
  have hab : (p - 2) / (p - 1) + 1 / (p - 1) = 1 := by
    rw [← add_div, show p - 2 + 1 = p - 1 by ring, div_self hp'.ne']
  have hm0 : ∀ᵐ x ∂μ, 0 ≤ u x ^ (p - 1) * w x := by
    filter_upwards [hu0, hw0] with x hx hy
    exact mul_nonneg (Real.rpow_nonneg hx _) hy
  obtain ⟨hi, hle⟩ := holder_powers ha hb hab hw0 hm0 hw hm
  refine (integral_mono_ae hu hi ?_).trans hle
  filter_upwards [hu0, hw0] with x hx hy
  apply le_of_eq
  rw [Real.mul_rpow (Real.rpow_nonneg hx _) hy,
    mul_left_comm, ← Real.rpow_add_of_nonneg hy ha.le hb.le, hab, Real.rpow_one,
    one_div, Real.rpow_rpow_inv hx hp'.ne']

/-- Mixed moment estimate with the same bound as the two pure moments. -/
theorem mixed_estimate {u w : ℝ → ℝ} {p B0 : ℝ} (hp : 2 < p)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hu : Integrable (fun x => u x ^ p) μ) (hw : Integrable (fun x => w x ^ p) μ)
    (huB : (∫ x, u x ^ p ∂μ) ≤ B0) (hwB : (∫ x, w x ^ p ∂μ) ≤ B0) :
    Integrable (fun x => u x ^ (p - 1) * w x) μ ∧
    (∫ x, u x ^ (p - 1) * w x ∂μ) ≤ B0 := by
  have hp' : 0 < p := by linarith
  have ha : 0 < (p - 1) / p := div_pos (by linarith) hp'
  have hb := one_div_pos.mpr hp'
  have hab : (p - 1) / p + 1 / p = 1 := by
    rw [← add_div, sub_add_cancel, div_self hp'.ne']
  have hf : ∀ᵐ x ∂μ, 0 ≤ u x ^ p := hu0.mono fun _ hx => Real.rpow_nonneg hx _
  have hg : ∀ᵐ x ∂μ, 0 ≤ w x ^ p := hw0.mono fun _ hx => Real.rpow_nonneg hx _
  obtain ⟨hi, hle⟩ := holder_powers ha hb hab hf hg hu hw
  have he : (fun x => (u x ^ p) ^ ((p - 1) / p) * (w x ^ p) ^ (1 / p)) =ᵐ[μ]
      fun x => u x ^ (p - 1) * w x := by
    filter_upwards [hu0, hw0] with x hx hy
    rw [← Real.rpow_mul hx, mul_div_cancel₀ _ hp'.ne', one_div, Real.rpow_rpow_inv hy hp'.ne']
  refine ⟨hi.congr he, ?_⟩
  rw [← integral_congr_ae he]
  have hu' := integral_nonneg_of_ae hf
  have hw' := integral_nonneg_of_ae hg
  have hB := hu'.trans huB
  refine hle.trans ((mul_le_mul (Real.rpow_le_rpow hu' huB ha.le)
    (Real.rpow_le_rpow hw' hwB hb.le) (Real.rpow_nonneg hw' _)
    (Real.rpow_nonneg hB _)).trans ?_)
  rw [← Real.rpow_add_of_nonneg hB ha.le hb.le, hab, Real.rpow_one]

end Sharp
