import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness limits for the two-atom example

The jumps have sizes 1 and 2√(e(1-e)) at ranks 1-e and 1/2.
Starting with the three values of the resulting step function, we prove
the sharpness ratios for the common envelope as e tends to zero from above.
-/

noncomputable section
open Filter Real Set Topology

namespace TwoAtom

/-- Half the size of the second jump. -/
def height (e : ℝ) := √(e * (1 - e))

/-- Half the squared distance of the two profiles. -/
def gap (e : ℝ) := e * (1 - e) - e * height e

/-- The p-th absolute moment of the common envelope. -/
def moment (p e : ℝ) :=
  1 / 2 * |-e - height e| ^ p + (1 / 2 - e) * |-e + height e| ^ p +
    e * |1 - e + height e| ^ p

/-- Maximum absolute value over the three intervals of constancy. -/
def supNorm (e : ℝ) :=
  max (max |-e - height e| |-e + height e|) |1 - e + height e|

private theorem small : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1 / 2 :=
  Ioo_mem_nhdsGT (by norm_num)

private theorem tend_zero : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem tend_const (c : ℝ) : Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 c) :=
  tendsto_const_nhds

theorem height_limit : Tendsto height (𝓝[>] 0) (𝓝 0) := by
  simpa [height] using (tend_zero.mul ((tend_const 1).sub tend_zero)).sqrt

theorem gap_ratio : Tendsto (fun e => gap e / e) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun e => 1 - e - height e) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tend_const 1).sub tend_zero).sub height_limit
  refine h.congr' ?_
  filter_upwards [small] with e he
  rw [gap, ← mul_sub, mul_div_cancel_left₀ _ he.1.ne']

private theorem scaled_power {p e : ℝ} (he : 0 < e) (x : ℝ) :
    |√e * x| ^ p / e = (√e) ^ (p - 2) * |x| ^ p := by
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg e),
    Real.mul_rpow (sqrt_nonneg e) (abs_nonneg x), Real.rpow_sub (sqrt_pos.mpr he),
    Real.rpow_two, sq_sqrt he.le, div_mul_eq_mul_div]

/-- The first two intervals contribute terms of order (√e)^(p-2)
after division by e. The last interval supplies the leading term. -/
theorem normalized_moment {e : ℝ} (he : 0 < e) (p : ℝ) :
    moment p e / e =
      (√e) ^ (p - 2) *
        (1 / 2 * |-√e - √(1 - e)| ^ p + (1 / 2 - e) * |-√e + √(1 - e)| ^ p) +
      |1 - e + height e| ^ p := by
  have h₁ : -e - height e = √e * (-√e - √(1 - e)) := by
    rw [height, sqrt_mul he.le, mul_sub, mul_neg, mul_self_sqrt he.le]
  have h₂ : -e + height e = √e * (-√e + √(1 - e)) := by
    rw [height, sqrt_mul he.le, mul_add, mul_neg, mul_self_sqrt he.le]
  rw [moment, h₁, h₂, add_div, add_div, mul_div_cancel_left₀ _ he.ne',
    mul_div_assoc, mul_div_assoc (1 / 2 - e), scaled_power he, scaled_power he]
  ring

/-- The common envelope has p-th absolute moment asymptotic to e. -/
theorem moment_ratio {p : ℝ} (hp : 2 < p) :
    Tendsto (fun e => moment p e / e) (𝓝[>] 0) (𝓝 1) := by
  have h₀ : Tendsto (fun e : ℝ => √e) (𝓝[>] 0) (𝓝 0) := by
    simpa using tend_zero.sqrt
  have h₁ : Tendsto (fun e : ℝ => √(1 - e)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tend_const 1).sub tend_zero).sqrt
  have hpow : Tendsto (fun e : ℝ => (√e) ^ (p - 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (sub_pos.mpr hp).ne'] using
      h₀.rpow_const (Or.inr (sub_pos.mpr hp).le)
  have hp' : 0 ≤ p := by linarith
  have hl := (h₀.neg.sub h₁).abs.rpow_const (Or.inr hp')
  have hm := (h₀.neg.add h₁).abs.rpow_const (Or.inr hp')
  have hr := (((tend_const 1).sub tend_zero).add height_limit).abs.rpow_const (Or.inr hp')
  have h := (hpow.mul (((tend_const (1/2)).mul hl).add
    (((tend_const (1/2)).sub tend_zero).mul hm))).add hr
  simp only [zero_mul, zero_add, sub_zero, add_zero, abs_one, Real.one_rpow] at h
  refine h.congr' ?_
  filter_upwards [small] with e he
  exact (normalized_moment he.1 p).symm

private theorem moment_nonneg {e : ℝ} (he : 0 < e) (he' : e < 1 / 2) (p : ℝ) :
    0 ≤ moment p e := by
  have h := sub_pos.mpr he'
  unfold moment
  positivity

private theorem denominator {e p : ℝ} (he : 0 < e) (he' : e < 1 / 2) (hp : 2 < p) :
    e ^ ((p - 2) / (p - 1)) * moment p e ^ (1 / (p - 1)) =
      e * (moment p e / e) ^ (1 / (p - 1)) := by
  have hs : (p - 2) / (p - 1) + 1 / (p - 1) = 1 := by
    rw [← add_div, show p - 2 + 1 = p - 1 by ring, div_self (by linarith)]
  rw [eq_sub_of_add_eq hs, Real.rpow_sub he, Real.rpow_one,
    Real.div_rpow (moment_nonneg he he' p) he.le]
  ring

/-- The ratio for each finite p greater than two, with deficit e. -/
theorem finite_ratio {p : ℝ} (hp : 2 < p) :
    Tendsto (fun e => gap e / (e ^ ((p - 2) / (p - 1)) * moment p e ^ (1 / (p - 1))))
      (𝓝[>] 0) (𝓝 1) := by
  have hd : Tendsto (fun e => (moment p e / e) ^ (1 / (p - 1))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (moment_ratio hp).rpow_const
      (p := 1 / (p - 1)) (Or.inl one_ne_zero)
  have h := gap_ratio.div hd one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [small] with e he
  rw [denominator he.1 he.2 hp, div_mul_eq_div_div]
  rfl

/-- The exact second moment, including the cross term. -/
theorem moment_two {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) :
    moment 2 e = 2 * e * (1 - e) + 2 * e * height e := by
  have hs : height e ^ 2 = e * (1 - e) :=
    sq_sqrt (mul_nonneg he (sub_nonneg.mpr he'))
  simp only [moment, Real.rpow_two, sq_abs]
  nlinarith only [hs]

theorem two_ratio : Tendsto (fun e => 2 * gap e / moment 2 e) (𝓝[>] 0) (𝓝 1) := by
  have hd : Tendsto (fun e => 1 - e + height e) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tend_const 1).sub tend_zero).add height_limit
  have h := gap_ratio.div hd one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [small] with e he
  change gap e / e / (1 - e + height e) = _
  rw [moment_two he.1.le (by linarith [he.2]), ← mul_add, mul_assoc,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_mul_eq_div_div]

theorem supNorm_limit : Tendsto supNorm (𝓝[>] 0) (𝓝 1) := by
  have hl := (tend_zero.neg.sub height_limit).abs
  have hm := (tend_zero.neg.add height_limit).abs
  have hr := (((tend_const 1).sub tend_zero).add height_limit).abs
  simpa [supNorm] using (hl.max hm).max hr

theorem infty_ratio : Tendsto (fun e => gap e / (e * supNorm e)) (𝓝[>] 0) (𝓝 1) := by
  have h := gap_ratio.div supNorm_limit one_ne_zero
  rw [div_one] at h
  refine h.congr' (Eventually.of_forall fun e => ?_)
  exact (div_mul_eq_div_div (gap e) e (supNorm e)).symm

private theorem violates {B : ℝ → ℝ} {C K : ℝ} (hK : 0 < K) (hC : C < K)
    (hB : ∀ᶠ e in 𝓝[>] 0, 0 ≤ B e)
    (h : Tendsto (fun e => 2 * gap e / B e) (𝓝[>] 0) (𝓝 K)) :
    ∀ᶠ e in 𝓝[>] 0, 0 < e ∧ e < 1 / 2 ∧ C * B e < 2 * gap e := by
  filter_upwards [small, hB, h.eventually (lt_mem_nhds (max_lt hK hC))] with e he hb hgt
  have hpos : 0 < B e := by
    rcases hb.eq_or_lt with h0 | hpos
    · exfalso
      have hgt' : 0 < 2 * gap e / B e := (le_max_left 0 C).trans_lt hgt
      rw [← h0, div_zero] at hgt'
      exact lt_irrefl _ hgt'
    exact hpos
  exact ⟨he.1, he.2, (lt_div_iff₀ hpos).mp ((le_max_right 0 C).trans_lt hgt)⟩

private theorem twice_ratio {B : ℝ → ℝ}
    (h : Tendsto (fun e => gap e / B e) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun e => 2 * gap e / B e) (𝓝[>] 0) (𝓝 2) := by
  simpa only [mul_one, mul_div_assoc] using (tend_const 2).mul h

/-- Every coefficient below two fails for all sufficiently small positive e. -/
theorem finite_sharp {p C : ℝ} (hp : 2 < p) (hC : C < 2) :
    ∀ᶠ e in 𝓝[>] 0, 0 < e ∧ e < 1 / 2 ∧
      C * (e ^ ((p - 2) / (p - 1)) * moment p e ^ (1 / (p - 1))) < 2 * gap e := by
  refine violates (by norm_num) hC ?_ (twice_ratio (finite_ratio hp))
  filter_upwards [small] with e he
  exact mul_nonneg (Real.rpow_nonneg he.1.le _) (Real.rpow_nonneg (moment_nonneg he.1 he.2 p) _)

theorem two_sharp {C : ℝ} (hC : C < 1) :
    ∀ᶠ e in 𝓝[>] 0, 0 < e ∧ e < 1 / 2 ∧ C * moment 2 e < 2 * gap e := by
  refine violates zero_lt_one hC ?_ two_ratio
  filter_upwards [small] with e he
  exact moment_nonneg he.1 he.2 _

theorem infty_sharp {C : ℝ} (hC : C < 2) :
    ∀ᶠ e in 𝓝[>] 0, 0 < e ∧ e < 1 / 2 ∧ C * (e * supNorm e) < 2 * gap e := by
  refine violates (by norm_num) hC ?_ (twice_ratio infty_ratio)
  filter_upwards [small] with e he
  exact mul_nonneg he.1.le ((abs_nonneg _).trans (le_max_right _ _))

end TwoAtom
