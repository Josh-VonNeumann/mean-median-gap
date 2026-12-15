import ClipReal
import Mathlib.Analysis.MeanInequalities

/-!
# Tangent and shift inequalities for real powers

The tangent of the absolute power is obtained from Young's inequality.
The shift estimate subtracts a linear term which disappears under centering.
-/

noncomputable section

namespace Sharp

/-- The signed power of order `p - 1`. -/
def phi (p x : ℝ) : ℝ := (max x 0) ^ (p - 1) - (max (-x) 0) ^ (p - 1)

theorem phi_mono {p : ℝ} (hp : 2 < p) : Monotone (phi p) := by
  intro x y hxy
  have he : 0 ≤ p - 1 := by linarith
  exact sub_le_sub
    (Real.rpow_le_rpow (le_max_right x 0) (max_le_max hxy le_rfl) he)
    (Real.rpow_le_rpow (le_max_right (-y) 0) (max_le_max (neg_le_neg hxy) le_rfl) he)

theorem phi_of_nonneg {p x : ℝ} (hp : 2 < p) (hx : 0 ≤ x) :
    phi p x = x ^ (p - 1) := by
  rw [phi, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),
    Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]

theorem phi_of_nonpos {p x : ℝ} (hp : 2 < p) (hx : x ≤ 0) :
    phi p x = -((-x) ^ (p - 1)) := by
  rw [phi, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx),
    Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_sub]

theorem phi_abs {p : ℝ} (hp : 2 < p) (x : ℝ) : |phi p x| = |x| ^ (p - 1) := by
  rcases le_total 0 x with hx | hx
  · rw [phi_of_nonneg hp hx, abs_of_nonneg hx, abs_of_nonneg (Real.rpow_nonneg hx _)]
  · rw [phi_of_nonpos hp hx, abs_of_nonpos hx, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx) _)]

private theorem rpow_mul_base {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) :
    x ^ q * x = x ^ (q + 1) := by
  rw [Real.rpow_add_of_nonneg hx hq zero_le_one, Real.rpow_one]

theorem phi_mul {p : ℝ} (hp : 2 < p) (x : ℝ) : phi p x * x = |x| ^ p := by
  rw [← show p - 1 + 1 = p by ring, ← rpow_mul_base (abs_nonneg x) (by linarith : 0 ≤ p - 1),
    sub_add_cancel]
  rcases le_total 0 x with hx | hx
  · rw [phi_of_nonneg hp hx, abs_of_nonneg hx]
  · rw [phi_of_nonpos hp hx, abs_of_nonpos hx, neg_mul, mul_neg]

/-- The global supporting line of the absolute power at `x`. -/
theorem tangent {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    |x| ^ p + p * (phi p x * y) ≤ |x + y| ^ p := by
  have hpq := Real.HolderConjugate.conjExponent (by linarith : 1 < p)
  have h := mul_le_mul_of_nonneg_left (Real.young_inequality (x + y) (phi p x) hpq) hpq.nonneg
  rw [phi_abs hp, ← Real.rpow_mul (abs_nonneg x), hpq.sub_one_mul_conj,
    mul_add, mul_div_cancel₀ _ hpq.ne_zero, mul_div_left_comm,
    hpq.div_conj_eq_sub_one, add_mul, mul_comm x (phi p x), phi_mul hp] at h
  linarith only [h]

/-- A shift of the signed power controls the positive power modulo a linear
term. For positive shifts choose the slope where the power equals the shift. -/
theorem shift_bound {p : ℝ} (hp : 2 < p) (c : ℝ) :
    ∃ a : ℝ, ∀ x : ℝ, (max x 0) ^ (p - 1) - a * x ≤ |phi p x - c| := by
  have he : p - 1 ≠ 0 := by linarith
  rcases le_or_gt c 0 with hc | hc
  · refine ⟨0, fun x => ?_⟩
    rw [zero_mul, sub_zero]
    rcases le_total 0 x with hx | hx
    · rw [phi_of_nonneg hp hx, max_eq_left hx]
      exact ((le_sub_self_iff _).mpr hc).trans (le_abs_self _)
    · rw [max_eq_right hx, Real.zero_rpow he]
      exact abs_nonneg _
  let b := c ^ (p - 1)⁻¹
  let a := b ^ (p - 2)
  have hb : 0 ≤ b := Real.rpow_nonneg hc.le _
  have ha : 0 ≤ a := Real.rpow_nonneg hb _
  have hd : 0 ≤ p - 2 := by linarith
  have hpow (t : ℝ) (ht : 0 ≤ t) : t ^ (p - 2) * t = t ^ (p - 1) := by
    rw [rpow_mul_base ht hd, show p - 2 + 1 = p - 1 by ring]
  have hab : a * b = c := (hpow b hb).trans (Real.rpow_inv_rpow hc.le he)
  refine ⟨a, fun x => ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, phi_of_nonneg hp hx]
    rcases le_total x b with h | h
    · have hle : x ^ (p - 1) ≤ a * x := by
        rw [← hpow x hx]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h hd) hx
      exact (sub_nonpos.mpr hle).trans (abs_nonneg _)
    · have hle : c ≤ a * x := hab ▸ mul_le_mul_of_nonneg_left h ha
      exact (sub_le_sub_left hle _).trans (le_abs_self _)
  · rw [max_eq_right hx, Real.zero_rpow he, phi_of_nonpos hp hx]
    have hn := neg_nonneg.mpr hx
    apply le_trans _ (neg_le_abs _)
    rcases le_total (-x) b with h | h
    · have hle : a * (-x) ≤ c := (mul_le_mul_of_nonneg_left h ha).trans_eq hab
      linarith only [hle, Real.rpow_nonneg hn (p - 1)]
    · have hle : a * (-x) ≤ (-x) ^ (p - 1) := by
        rw [← hpow (-x) hn]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb h hd) hn
      linarith only [hle, hc]

end Sharp
