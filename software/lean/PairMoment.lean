import Pair

/-!
# Moments of the two-step envelope

The three intervals of constancy give a formula for the integral of any
real-valued function of the envelope. In particular the absolute moments
are finite, with explicit weights, and the largest absolute value occurs
on the last interval.
-/

noncomputable section
open MeasureTheory Gram Set Filter

namespace Pair

theorem values_H {e : ℝ} (he' : e < 1 / 2) :
    ∀ᵐ x ∂μ, H e x =
      if x ≤ 1 / 2 then -e - Real.sqrt (e * (1 - e))
      else if x ≤ 1 - e then -e + Real.sqrt (e * (1 - e))
      else 1 - e + Real.sqrt (e * (1 - e)) := by
  filter_upwards [Lp.coeFn_add (f e) (g e),
    Lp.coeFn_smul (2 * Real.sqrt (e * (1 - e))) (k (1 / 2)),
    k_value (1 - e), k_value (1 / 2)] with x hadd hsm h₁ h₂
  rw [H, hadd, Pi.add_apply, g, f, hsm, Pi.smul_apply, smul_eq_mul, h₁, h₂]
  split_ifs <;> linarith

private def piece (a b c : ℝ) := (Ioc a b).indicator (fun _ => c)

private theorem int_piece (a b c : ℝ) : Integrable (piece a b c) μ :=
  (integrable_const c).indicator measurableSet_Ioc

private theorem eval_piece {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (c : ℝ) :
    (∫ x, piece a b c x ∂μ) = (b-a)*c := by
  have hs : Ioc a b ⊆ Ioc (0 : ℝ) 1 := fun _ hx => ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  rw [piece, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hs,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem integrate_H {e : ℝ} (he : 0 < e) (he' : e < 1 / 2) (φ : ℝ → ℝ) :
    Integrable (fun x => φ (H e x)) μ ∧
    (∫ x, φ (H e x) ∂μ) =
      1 / 2 * φ (-e - Real.sqrt (e * (1 - e))) +
      (1 / 2 - e) * φ (-e + Real.sqrt (e * (1 - e))) +
      e * φ (1 - e + Real.sqrt (e * (1 - e))) := by
  let a := φ (-e - Real.sqrt (e * (1 - e)))
  let b := φ (-e + Real.sqrt (e * (1 - e)))
  let c := φ (1 - e + Real.sqrt (e * (1 - e)))
  have eq : (fun x => φ (H e x)) =ᵐ[μ]
      fun x => piece 0 (1/2) a x + piece (1/2) (1-e) b x + piece (1-e) 1 c x := by
    filter_upwards [ae_interior, values_H he'] with x hx hval
    simp only [hval, piece, indicator, mem_Ioc, hx.1, hx.2.le, true_and, and_true, a, b, c]
    rcases le_or_gt x (1/2) with hl | hl
    · have hu : x ≤ 1-e := by linarith
      simp only [hl, hu, not_lt.mpr hl, not_lt.mpr hu, false_and, if_true, if_false, add_zero]
    · rcases le_or_gt x (1-e) with hm | hm
      · simp only [hl, not_le.mpr hl, hm, not_lt.mpr hm, and_self, if_true, if_false,
          zero_add, add_zero]
      · simp only [not_le.mpr hl, hm, not_le.mpr hm, and_false, if_true, if_false, zero_add]
  have i₁ := int_piece 0 (1/2) a
  have i₂ := int_piece (1/2) (1-e) b
  have i₃ := int_piece (1-e) 1 c
  refine ⟨((i₁.add i₂).add i₃).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_add (i₁.add'' i₂) i₃, integral_add i₁ i₂,
    eval_piece le_rfl (by norm_num) (by norm_num),
    eval_piece (by norm_num) (by linarith) (by linarith),
    eval_piece (by linarith) (by linarith) le_rfl]
  unfold a b c
  ring

theorem finite_H {e : ℝ} (he : 0 < e) (he' : e < 1 / 2) (p : ℝ) :
    Sharp.FiniteMoment (H e) p :=
  (integrate_H he he' (fun y => |y| ^ p)).1

theorem moment_H {e : ℝ} (he : 0 < e) (he' : e < 1 / 2) (p : ℝ) :
    Sharp.moment (H e) p =
      1 / 2 * |-e - Real.sqrt (e * (1 - e))| ^ p +
      (1 / 2 - e) * |-e + Real.sqrt (e * (1 - e))| ^ p +
      e * |1 - e + Real.sqrt (e * (1 - e))| ^ p :=
  (integrate_H he he' (fun y => |y| ^ p)).2

theorem bound_H {e : ℝ} (he : 0 < e) (he' : e < 1 / 2) :
    ∀ᵐ x ∂μ, |H e x| ≤ 1 - e + Real.sqrt (e * (1 - e)) := by
  filter_upwards [values_H he'] with x hx
  rw [hx]
  split_ifs <;> apply abs_le.mpr <;> constructor <;>
    linarith [Real.sqrt_nonneg (e * (1 - e))]

theorem bound_max_H {e : ℝ} (he : 0 < e) (he' : e < 1 / 2) :
    ∀ᵐ x ∂μ, |H e x| ≤ max (max |-e - Real.sqrt (e * (1 - e))|
      |-e + Real.sqrt (e * (1 - e))|) |1 - e + Real.sqrt (e * (1 - e))| :=
  (bound_H he he').mono fun _ hx => (hx.trans (le_abs_self _)).trans (le_max_right _ _)

end Pair
