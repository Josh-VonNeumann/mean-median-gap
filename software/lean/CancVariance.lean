import CancDual
import CancPotential
import CancFubini

/-!
# Variance differences of centered quantiles

Integrating a pair of centered steps recovers the covariance kernel.
Two applications of the pairing identity turn a potential tested against
a slope difference into a difference of squared moments.
-/

noncomputable section
open MeasureTheory Gram Set Filter
open scoped InnerProductSpace

namespace Canc

private theorem unit_ae : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

private theorem step_repr (t : ℝ) : ⇑(k t) =ᵐ[μ] step t := by
  unfold k
  filter_upwards [unit_ae, Lp.coeFn_sub (tail t) ((1-t) • tail 0),
    Lp.coeFn_smul (1-t) (tail 0),
    indicatorConstLp_coeFn (μ := μ) (p := 2)
      (hs := measurableSet_Ioc (a := t) (b := (1:ℝ))) (hμs := measure_ne_top μ _)
      (c := (1:ℝ)),
    indicatorConstLp_coeFn (μ := μ) (p := 2)
      (hs := measurableSet_Ioc (a := (0:ℝ)) (b := (1:ℝ))) (hμs := measure_ne_top μ _)
      (c := (1:ℝ))] with x hx hsub hsmul ht hz
  change tail t x = _ at ht
  change tail 0 x = _ at hz
  simp only [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, ht, hz, indicator,
    mem_Ioc, hx.1, hx.2, and_true, if_true, mul_one, step]

/-- Gram identity for the explicit representatives of the centered steps. -/
theorem step_gram {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x, step s x * step t x ∂μ) = min t s - t * s := by
  calc
    _ = ⟪k t, k s⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [step_repr s, step_repr t] with x hx hy
      simp only [hx, hy, RCLike.inner_apply, RCLike.conj_to_real]
    _ = _ := by
      rcases le_total t s with h | h
      · rw [inner_k t s ht.1 h hs.2, min_eq_left h]
        ring
      · rw [real_inner_comm, inner_k s t hs.1 h ht.2, min_eq_right h]
        ring

variable {f g h : ℝ → ℝ}

/-- Testing against the constant function verifies centering. -/
theorem changeQ_mean_zero (hf : Integrable f μ) :
    (∫ x, changeQ f x ∂μ) = 0 := by
  have h := changeQ_pairing (integrable_const (1 : ℝ)) hf
  simp only [one_mul, mul_one] at h
  rw [h]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [unit_ae] with t ht
  change (∫ x, step t x ∂μ) * f t = 0
  rw [← integral_congr_ae (step_repr t), Gram.mean_zero t ht.1.le ht.2, zero_mul]

/-- Pairing a centered quantile with one step gives the variance potential. -/
theorem dual_changeQ (hf : Integrable f μ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dual (changeQ f) t = pot f t := by
  have hi : Integrable (step t) μ :=
    ((Lp.memLp (k t)).integrable fact_one_le_two_ennreal.elim).congr (step_repr t)
  rw [dual, changeQ_pairing hi hf, pot]
  apply integral_congr_ae
  filter_upwards [unit_ae] with s hs
  exact congrArg (fun a => a * f s) (step_gram ⟨hs.1.le, hs.2⟩ ht)

theorem pot_pairing (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ t, pot g t * h t ∂μ) = ∫ x, changeQ g x * changeQ h x ∂μ := by
  rw [changeQ_pairing (integrable_changeQ hg) hh]
  apply integral_congr_ae
  filter_upwards [unit_ae] with t ht
  exact congrArg (fun a => a * h t) (dual_changeQ hg ⟨ht.1.le, ht.2⟩).symm

private theorem step_bound (x : ℝ) : ∀ᵐ t ∂μ, ‖step t x‖ ≤ 1 := by
  filter_upwards [unit_ae] with t ht
  obtain ⟨a,b⟩ := ht
  rw [step, Real.norm_eq_abs, abs_le]
  split_ifs <;> constructor <;> linarith

private theorem int_step (hf : Integrable f μ) (x : ℝ) :
    Integrable (fun t => step t x * f t) μ := by
  have hm : Measurable (fun t => step t x) :=
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).sub (measurable_const.sub measurable_id)
  exact hf.bdd_mul' hm.aestronglyMeasurable (step_bound x)

theorem changeQ_add (hg : Integrable g μ) (hh : Integrable h μ) (x : ℝ) :
    changeQ (fun t => g t + h t) x = changeQ g x + changeQ h x := by
  unfold changeQ
  simp_rw [mul_add]
  exact integral_add (int_step hg x) (int_step hh x)

theorem changeQ_sub (hg : Integrable g μ) (hh : Integrable h μ) (x : ℝ) :
    changeQ (fun t => g t - h t) x = changeQ g x - changeQ h x := by
  unfold changeQ
  simp_rw [mul_sub]
  exact integral_sub (int_step hg x) (int_step hh x)

theorem changeQ_bound (hf : Integrable f μ) (x : ℝ) :
    ‖changeQ f x‖ ≤ ∫ t, |f t| ∂μ := by
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (int_step hf x).norm hf.abs ?_)
  filter_upwards [step_bound x] with t ht
  change ‖step t x * f t‖ ≤ |f t|
  rw [norm_mul, Real.norm_eq_abs (f t)]
  exact mul_le_of_le_one_left (abs_nonneg _) ht

theorem integrable_changeQ_sq (hf : Integrable f μ) :
    Integrable (fun x => (changeQ f x)^2) μ := by
  simp_rw [sq]
  exact (integrable_changeQ hf).bdd_mul' (integrable_changeQ hf).aestronglyMeasurable
    (Eventually.of_forall (changeQ_bound hf))

/-- Polarization of the potential gives the literal difference of variances. -/
theorem variance_identity (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ t, pot (fun s => g s + h s) t * (g t - h t) ∂μ) =
      (∫ x, (changeQ g x)^2 ∂μ) - ∫ x, (changeQ h x)^2 ∂μ := by
  rw [pot_pairing (g := fun s => g s + h s) (h := fun t => g t - h t) (hg.add hh) (hg.sub hh),
    ← integral_sub (integrable_changeQ_sq hg) (integrable_changeQ_sq hh)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change changeQ (fun t => g t + h t) x * changeQ (fun t => g t - h t) x = _
  rw [changeQ_add hg hh, changeQ_sub hg hh]
  ring

end Canc
