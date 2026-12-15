import Gram
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Dual representation of a centered quantile change

A bounded test function extracts the absolute value of the change.
The centered step is jointly measurable and bounded on the rank square,
so Fubini applies to every integrable slope difference.
-/

noncomputable section
open MeasureTheory Gram Set Filter

namespace Canc

/-- Change of a centered quantile induced by the slope difference f. -/
def changeQ (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t, ((if t < x then (1 : ℝ) else 0) - (1 - t)) * f t ∂μ

private theorem step_product {u f : ℝ → ℝ} (hu : Integrable u μ) (hf : Integrable f μ) :
    Integrable (fun z : ℝ × ℝ =>
      ((if z.2 < z.1 then (1 : ℝ) else 0) - (1 - z.2)) * (u z.1 * f z.2)) (μ.prod μ) := by
  have hm : Measurable (fun z : ℝ × ℝ =>
      (if z.2 < z.1 then (1 : ℝ) else 0) - (1 - z.2)) :=
    (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      measurable_const measurable_const).sub (measurable_const.sub measurable_snd)
  refine (hu.mul_prod hf).bdd_mul' (c := 1) hm.aestronglyMeasurable ?_
  have ht : ∀ᵐ z : ℝ × ℝ ∂μ.prod μ, z.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with z hz
  obtain ⟨h₁,h₂⟩ := hz
  rw [Real.norm_eq_abs, abs_le]
  split_ifs <;> constructor <;> linarith

theorem integrable_changeQ {f : ℝ → ℝ} (hf : Integrable f μ) :
    Integrable (changeQ f) μ := by
  have h := step_product (integrable_const (1 : ℝ)) hf
  simp only [one_mul] at h
  exact h.integral_prod_left

/-- Fubini identity for an arbitrary integrable test function. -/
theorem changeQ_pairing {u f : ℝ → ℝ} (hu : Integrable u μ) (hf : Integrable f μ) :
    (∫ x, u x * changeQ f x ∂μ) =
      ∫ t, (∫ x, ((if t < x then (1 : ℝ) else 0) - (1 - t)) * u x ∂μ) * f t ∂μ := by
  have h := integral_integral_swap (μ := μ) (ν := μ)
    (f := fun x t => ((if t < x then (1 : ℝ) else 0) - (1 - t)) * (u x * f t))
    (step_product hu hf)
  calc
    _ = ∫ x, ∫ t, ((if t < x then (1 : ℝ) else 0) - (1 - t)) * (u x * f t) ∂μ ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change u x * changeQ f x = _
      rw [changeQ, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => mul_left_comm _ _ _)
    _ = _ := by
      rw [h]
      simp_rw [← mul_assoc, integral_mul_const]

/-- A sign test realizes the L¹ norm of the centered change. -/
theorem changeQ_dual {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∃ u : ℝ → ℝ, Integrable u μ ∧ (∀ᵐ x ∂μ, |u x| ≤ 1) ∧
      (∫ x, |changeQ f x| ∂μ) =
        ∫ t, (∫ x, ((if t < x then (1 : ℝ) else 0) - (1 - t)) * u x ∂μ) * f t ∂μ := by
  let s := fun y : ℝ => if 0 ≤ y then (1 : ℝ) else -1
  have hs : Measurable s :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  let u := fun x => s (changeQ f x)
  have hb : ∀ᵐ x ∂μ, |u x| ≤ 1 := by
    apply Eventually.of_forall
    intro x
    simp only [u, s]
    split_ifs <;> simp
  have hu : Integrable u μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (hs.comp_aemeasurable (integrable_changeQ hf).aemeasurable).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, u] using hb
  refine ⟨u, hu, hb, ?_⟩
  rw [← changeQ_pairing hu hf]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [u, s]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

end Canc
