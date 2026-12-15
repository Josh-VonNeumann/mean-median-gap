import Association
import Mixed
import Tangent
import ClippedPower
import Variation

/-!
# Quantitative control of an increasing component

The key lower bound comes from the tangent to an absolute power and
a centered signed-power inequality. This is where an upper bound on
the increments of both quantiles improves the coefficient.
-/
noncomputable section
open Gram Filter Set MeasureTheory
open scoped InnerProductSpace

namespace Sharp

variable {p : ℝ} {f u : E}

theorem mass_nn (f : E) : 0 ≤ mass f := integral_nonneg fun _ => abs_nonneg _
theorem moment_nn (f : E) (p : ℝ) : 0 ≤ moment f p :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem int_phi (hp : 2 < p) (hf : FiniteMoment f p) :
    Integrable (fun x => phi p (f x)) μ := by
  have m := (phi_mono hp).measurable.comp_aemeasurable (int_one f).aemeasurable
  refine (power_down hp hf).mono' m.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs, phi_abs hp]

theorem int_phi_mul (hp : 2 < p) (hf : FiniteMoment f p) (hu : FiniteMoment u p) :
    Integrable (fun x => phi p (f x) * u x) μ := by
  refine (mixed_int hp hf hu).mono'
    ((int_phi hp hf).aestronglyMeasurable.mul (int_one u).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_mul, phi_abs hp]

theorem shift_integral (hp : 2 < p) (hf : FiniteMoment f p) (hc : Centered f) (c : ℝ) :
    (∫ x, pospow f p x ∂μ) ≤ ∫ x, |phi p (f x) - c| ∂μ := by
  obtain ⟨a, ha⟩ := shift_bound hp c
  have hh : (∫ x, pospow f p x - a * f x ∂μ) ≤ ∫ x, |phi p (f x) - c| ∂μ :=
    integral_mono ((pospow_int hp hf).sub ((int_one f).const_mul a))
      (((int_phi hp hf).sub (integrable_const c)).abs) (fun x => ha (f x))
  unfold Centered at hc
  rwa [integral_sub (pospow_int hp hf) ((int_one f).const_mul a), integral_const_mul,
       hc, mul_zero, sub_zero] at hh

theorem phi_covariance (hp : 2 < p) (ifn : Increasing f) (ic : Centered f)
    (iun : Increasing u) (uc : Centered u) (hf : FiniteMoment f p) (hu : FiniteMoment u p) :
    mass u / 2 * (∫ x, pospow f p x ∂μ) ≤ ∫ x, phi p (f x) * u x ∂μ := by
  have hy : Inc (fun x => phi p (f x)) := by
    obtain ⟨q, hq, eq⟩ := ifn
    exact ⟨fun x => phi p (q x), (fun _ hx _ hz h => phi_mono hp (hq hx hz h)),
      eq.mono fun _ he => congrArg (phi p) he⟩
  obtain ⟨c, h⟩ := cov_lower hy (show Inc (⇑u) from iun)
    (int_phi hp hf) (int_one u) (int_phi_mul hp hf hu) uc
  exact (mul_le_mul_of_nonneg_left (shift_integral hp hf ic c)
    (div_nonneg (mass_nn u) (by norm_num : (0:ℝ) ≤ 2))).trans h

/-- A moment increment pays for the whole clipping shift. -/
theorem quantitative_moment (hp : 2 < p) (ifn : Increasing f) (ic : Centered f)
    (iun : Increasing u) (uc : Centered u) (h : FiniteMoment (f+u) p) :
    moment f p + (p * (mass u / 2)) * (∫ x, pospow f p x ∂μ) ≤ moment (f+u) p := by
  have hf : FiniteMoment f p := part_integrable hp ifn iun h
  have hu : FiniteMoment u p := part_integrable hp iun ifn (by rw [add_comm]; exact h)
  have hcov := phi_covariance hp ifn ic iun uc hf hu
  have hpt : (∫ x, |f x|^p + p * (phi p (f x) * u x) ∂μ) ≤ moment (f+u) p := by
    apply integral_mono_ae (Integrable.add hf ((int_phi_mul hp hf hu).const_mul p)) h
    filter_upwards [Lp.coeFn_add f u] with x hx
    change |f x| ^ p + p * (phi p (f x) * u x) ≤ |(f + u) x| ^ p
    rw [hx, Pi.add_apply]
    exact tangent hp _ _
  rw [integral_add hf ((int_phi_mul hp hf hu).const_mul p), integral_const_mul] at hpt
  rw [mul_assoc p]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcov (by linarith : 0 ≤ p))).trans hpt

theorem component_bound (hp : 2 < p) (ifn : Increasing f) (ic : Centered f)
    (iun : Increasing u) (uc : Centered u) (h : FiniteMoment (f+u) p) :
    moment f p ≤ moment (f+u) p := by
  refine (le_add_of_nonneg_right ?_).trans (quantitative_moment hp ifn ic iun uc h)
  exact mul_nonneg (mul_nonneg (by linarith) (div_nonneg (mass_nn u) (by norm_num : (0:ℝ) ≤ 2)))
    (integral_nonneg fun x => Real.rpow_nonneg (le_max_right _ _) _)

end Sharp
