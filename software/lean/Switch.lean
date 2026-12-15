import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving and fixed switching ranks with variance-preserving competitors

For the slope band [1,2], we exhibit two families of pairs of piecewise affine
quantiles with exactly equal variance. If the switch moves, deficit and squared
distance both have order q³. If the switch is fixed at the endpoint, deficit
has order q² and squared distance has order q³.
All moment formulas are proved for real interval integrals.

The identification of the reference as an optimizer and the transport
interpretation of the distance are separate mathematical results.
-/

noncomputable section
open MeasureTheory Set
namespace Switch

def mean (Q : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, Q x
def second (Q : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, (Q x)^2
def variance (Q : ℝ → ℝ) : ℝ := second Q - (mean Q)^2
def gap (Q : ℝ → ℝ) : ℝ := mean Q - Q (1/2)
def centeredDistSq (Q R : ℝ → ℝ) : ℝ := variance (fun x => Q x - R x)

/-- The finite-difference version of the slope constraint. -/
def InBand (Q : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, u ≤ v → v - u ≤ Q v - Q u ∧ Q v - Q u ≤ 2 * (v - u)

def hinge (s u : ℝ) := max 0 (u-s)
def spline (p s z k a b c u : ℝ) : ℝ :=
  k*u + a*hinge p u + b*hinge s u + c*hinge z u

/-- Reference slopes 1, 2, 2, 1. -/
def reference (q : ℝ) := spline (1/2) (1-2*q) (1-q) 1 1 0 (-1)
/-- Perturbed slopes 1, 2, 2-t, 2. -/
def competitor (q t : ℝ) := spline (1/2) (1-2*q) (1-q) 1 1 (-t) t

private lemma inc_hinge {u v : ℝ} (huv : u ≤ v) (s : ℝ) :
    0 ≤ hinge s v - hinge s u ∧ hinge s v - hinge s u ≤ v-u := by
  unfold hinge
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

private lemma inc_anti {u v s r : ℝ} (huv : u ≤ v) (hsr : s ≤ r) :
    hinge r v - hinge r u ≤ hinge s v - hinge s u := by
  unfold hinge
  simp only [max_def]
  split_ifs <;> linarith

theorem reference_band {q : ℝ} (hq : q ≤ 1/4) : InBand (reference q) := by
  intro u v huv
  have h := inc_anti huv (show (1:ℝ)/2 ≤ 1-q by linarith)
  have h1 := (inc_hinge huv (1/2)).2
  have h2 := (inc_hinge huv (1-q)).1
  unfold reference spline
  constructor <;> linarith

theorem competitor_band {q t : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1/4) (ht : t ∈ Icc (0:ℝ) 1) :
    InBand (competitor q t) := by
  intro u v huv
  have h := inc_anti huv (show (1:ℝ)/2 ≤ 1-2*q by linarith)
  have h1 := (inc_hinge huv (1/2)).2
  have h2 := (inc_hinge huv (1-q)).1
  have h3 := inc_anti huv (show 1-2*q ≤ 1-q by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 ht.1
  have h5 := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr h3)
  unfold competitor spline
  constructor <;> linarith

/-! Exact integrations over the four affine pieces. -/
private def P (a b x : ℝ) := a/2 * x^2 + b*x
private def R (a b x : ℝ) := (a^2/3)*x^3 + (a*b)*x^2 + (b^2)*x

private lemma primitiveP (a b x : ℝ) : HasDerivAt (P a b) (a*x+b) x := by
  convert (((hasDerivAt_pow 2 x).const_mul (a/2)).add
    ((hasDerivAt_id' x).const_mul b)) using 1
  norm_num
  ring

private lemma primitiveR (a b x : ℝ) : HasDerivAt (R a b) ((a*x+b)^2) x := by
  convert ((((hasDerivAt_pow 3 x).const_mul (a^2/3)).add
    ((hasDerivAt_pow 2 x).const_mul (a*b))).add
    ((hasDerivAt_id' x).const_mul (b^2))) using 1
  norm_num
  ring

private def Knots (p s z : ℝ) : Prop := 0 ≤ p ∧ p ≤ s ∧ s ≤ z ∧ z ≤ 1

private lemma movingKnots {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1/4) :
    Knots (1/2) (1-2*q) (1-q) := by
  unfold Knots
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private def pieceSum (F : ℝ → ℝ → ℝ → ℝ) (p s z k a b c : ℝ) :=
  F k 0 p - F k 0 0 +
  (F (k+a) (-a*p) s - F (k+a) (-a*p) p) +
  (F (k+a+b) (-a*p-b*s) z - F (k+a+b) (-a*p-b*s) s) +
  (F (k+a+b+c) (-a*p-b*s-c*z) 1 - F (k+a+b+c) (-a*p-b*s-c*z) z)

private lemma integrate {p s z : ℝ} (h : Knots p s z) (k a b c : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ) (hg : Continuous G)
    (hF : ∀ r s x, HasDerivAt (F r s) (G (r*x+s)) x) :
    (∫ x in (0:ℝ)..1, G (spline p s z k a b c x)) = pieceSum F p s z k a b c := by
  obtain ⟨h0, hs, hz, hz1⟩ := h
  have hcont : Continuous (fun x => G (spline p s z k a b c x)) := by
    apply hg.comp
    unfold spline hinge
    fun_prop
  have aux (l u r y : ℝ) (hle : l ≤ u)
      (ha : ∀ x : ℝ, l ≤ x → x ≤ u → spline p s z k a b c x = r*x+y) :
      (∫ x in l..u, G (spline p s z k a b c x)) = F r y u - F r y l := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F r y) ?_
      (hcont.intervalIntegrable l u)
    intro x hx
    rw [uIcc_of_le hle] at hx
    rw [ha x hx.1 hx.2]
    exact hF _ _ _
  unfold pieceSum
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 z)
      (hcont.intervalIntegrable z 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 s)
      (hcont.intervalIntegrable s z),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 p)
      (hcont.intervalIntegrable p s)]
  congr 1
  · congr 1
    · congr 1
      · apply aux (hle := by linarith)
        intro x hl hu
        unfold spline hinge
        rw [max_eq_left (by linarith : x-p ≤ 0), max_eq_left (by linarith : x-s ≤ 0),
            max_eq_left (by linarith : x-z ≤ 0)]
        ring
      · apply aux (hle := by linarith)
        intro x hl hu
        unfold spline hinge
        rw [max_eq_right (by linarith : 0 ≤ x-p), max_eq_left (by linarith : x-s ≤ 0),
            max_eq_left (by linarith : x-z ≤ 0)]
        ring
    · apply aux (hle := by linarith)
      intro x hl hu
      unfold spline hinge
      rw [max_eq_right (by linarith : 0 ≤ x-p), max_eq_right (by linarith : 0 ≤ x-s),
          max_eq_left (by linarith : x-z ≤ 0)]
      ring
  · apply aux (hle := by linarith)
    intro x hl hu
    unfold spline hinge
    rw [max_eq_right (by linarith : 0 ≤ x-p), max_eq_right (by linarith : 0 ≤ x-s),
        max_eq_right (by linarith : 0 ≤ x-z)]
    ring

private lemma mean_eq {p s z : ℝ} (h : Knots p s z) (k a b c : ℝ) :
    mean (spline p s z k a b c) = pieceSum P p s z k a b c :=
  integrate h k a b c P (fun x => x) continuous_id primitiveP

private lemma second_eq {p s z : ℝ} (h : Knots p s z) (k a b c : ℝ) :
    second (spline p s z k a b c) = pieceSum R p s z k a b c :=
  integrate h k a b c R (fun x => x^2) (by fun_prop) primitiveR

/-! Reduction of the three statistics to explicit polynomials. -/

def A (t : ℝ) := (3*t-1)/2
def B (t : ℝ) := 4*t^2/3 - t + 1/3
def D (t : ℝ) := 4*t^2/3 + 14*t/3 - 1
def E (q t : ℝ) := q*D t - A t*(7/4 + q^2*(1+A t))

theorem reference_variance {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1/4) :
    variance (reference q) = 37/192 - q^2 * (7/8 - q + q^2/4) := by
  unfold variance reference
  rw [second_eq (movingKnots h0 hq), mean_eq (movingKnots h0 hq)]
  unfold pieceSum R P
  ring

theorem deficit_eq {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1/4) (t : ℝ) :
    gap (reference q) - gap (competitor q t) = q^2 * A t := by
  unfold gap reference competitor
  rw [mean_eq (movingKnots h0 hq), mean_eq (movingKnots h0 hq)]
  unfold spline hinge
  rw [max_eq_left (by linarith : 1/2 - (1-2*q) ≤ 0),
      max_eq_left (by linarith : 1/2 - (1-q) ≤ 0)]
  unfold pieceSum P A
  ring

theorem distance_eq {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1/4) (t : ℝ) :
    centeredDistSq (competitor q t) (reference q) = q^3 * (B t - q*(A t)^2) := by
  have he : (fun x => competitor q t x - reference q x) = spline (1/2) (1-2*q) (1-q) 0 0 (-t) (1+t) := by
    funext x
    unfold competitor reference spline
    ring
  unfold centeredDistSq variance
  rw [he, second_eq (movingKnots h0 hq), mean_eq (movingKnots h0 hq)]
  unfold pieceSum R P A B
  ring

theorem variance_change {q : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1/4) (t : ℝ) :
    variance (competitor q t) - variance (reference q) = q^2 * E q t := by
  rw [reference_variance h0 hq]
  unfold variance competitor
  rw [second_eq (movingKnots h0 hq), mean_eq (movingKnots h0 hq)]
  unfold pieceSum R P E D A
  ring

/-! A continuous scalar root restores the variance, with quantitative estimates. -/

theorem root_exists {q : ℝ} (h0 : 0 < q) (hq : q ≤ 1/4) :
    ∃ t ∈ Icc (1/3:ℝ) (1/2), E q t = 0 := by
  have hc : Continuous (E q) := by
    unfold E A D
    fun_prop
  have hl : 0 ≤ E q (1/3) := by
    unfold E A D
    linarith
  have hr : E q (1/2) ≤ 0 := by
    unfold E A D
    linarith [sq_nonneg q]
  exact intermediate_value_Icc' (by norm_num : (1/3:ℝ) ≤ 1/2) hc.continuousOn
    (show (0:ℝ) ∈ Icc (E q (1/2)) (E q (1/3)) from ⟨hr, hl⟩)

private lemma A_range {t : ℝ} (ht : t ∈ Icc (1/3:ℝ) (1/2)) :
    0 ≤ A t ∧ A t ≤ 1/4 := by
  unfold A
  constructor <;> linarith [ht.1, ht.2]

private lemma D_range {t : ℝ} (ht : t ∈ Icc (1/3:ℝ) (1/2)) :
    19/27 ≤ D t ∧ D t ≤ 5/3 := by
  unfold D
  constructor
  · nlinarith [ht.1, sq_nonneg (t-1/3)]
  · nlinarith [ht.1, ht.2]

theorem root_bounds {q t : ℝ} (h0 : 0 < q) (hq : q ≤ 1/4)
    (ht : t ∈ Icc (1/3:ℝ) (1/2)) (he : E q t = 0) :
    q/3 ≤ A t ∧ A t ≤ q := by
  obtain ⟨ha, hb⟩ := A_range ht
  obtain ⟨hc, hd⟩ := D_range ht
  have hf : 7/4 + q^2*(1+A t) ≤ 2 := by
    have hq2 : q^2 ≤ 1/16 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg q)]
  have hg : 7/4 ≤ 7/4 + q^2*(1+A t) := by
    have : 0 ≤ q^2*(1+A t) := by positivity
    linarith
  unfold E at he
  constructor
  · linarith [mul_le_mul_of_nonneg_left hc h0.le, mul_le_mul_of_nonneg_left hf ha]
  · linarith [mul_le_mul_of_nonneg_left hd h0.le, mul_le_mul_of_nonneg_left hg ha]

theorem distance_bounds {q t : ℝ} (h0 : 0 ≤ q) (hq : q ≤ 1/4)
    (ht : t ∈ Icc (1/3:ℝ) (1/2)) :
    1/8 ≤ B t - q*(A t)^2 ∧ B t - q*(A t)^2 ≤ 1/4 := by
  obtain ⟨ha, hb⟩ := A_range ht
  have hl : 7/48 ≤ B t := by
    unfold B
    linarith [sq_nonneg (t-3/8)]
  have hr : B t ≤ 1/4 := by
    unfold B
    nlinarith [ht.1, ht.2]
  have hs : (A t)^2 ≤ 1/16 := by nlinarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left hs h0]
  · linarith [mul_nonneg h0 (sq_nonneg (A t))]

/-- An explicit family of admissible quantiles on the same variance level
with both deficit and squared distance of order q³. -/
theorem moving_switch (q : ℝ) (h0 : 0 < q) (hq : q ≤ 1/4) :
    ∃ t ∈ Icc (1/3:ℝ) (1/2),
      InBand (reference q) ∧ InBand (competitor q t) ∧
      variance (competitor q t) = variance (reference q) ∧
      variance (reference q) = 37/192 - q^2 * (7/8 - q + q^2/4) ∧
      gap (reference q) - gap (competitor q t) ∈ Icc (q^3/3) (q^3) ∧
      centeredDistSq (competitor q t) (reference q) ∈ Icc (q^3/8) (q^3/4) := by
  obtain ⟨t, ht, he⟩ := root_exists h0 hq
  have ht' : t ∈ Icc (0:ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
  refine ⟨t, ht, reference_band hq, competitor_band h0.le hq ht', ?_,
    reference_variance h0.le hq, ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [variance_change h0.le hq, he, mul_zero]
  · rw [deficit_eq h0.le hq]
    obtain ⟨lo, hi⟩ := root_bounds h0 hq ht he
    constructor
    · linarith [mul_le_mul_of_nonneg_left lo (sq_nonneg q)]
    · linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg q)]
  · rw [distance_eq h0.le hq]
    have h3 : 0 ≤ q^3 := by positivity
    obtain ⟨lo, hi⟩ := distance_bounds h0.le hq ht
    constructor
    · linarith [mul_le_mul_of_nonneg_left lo h3]
    · linarith [mul_le_mul_of_nonneg_left hi h3]

/-! The same band with a fixed switch at the peak. -/

def peak (u : ℝ) := u + hinge (1/2) u
def perturb (x t : ℝ) := spline x (1/2) (1-x) 2 (-1) 1 (-t)

private lemma peak_as_spline (x : ℝ) :
    peak = spline x (1/2) (1-x) 1 0 1 0 := by
  funext u
  unfold peak spline
  ring

private lemma fixedKnots {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1/4) :
    Knots x (1/2) (1-x) := by
  unfold Knots
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem peak_band : InBand peak := by
  intro u v huv
  obtain ⟨hl, hr⟩ := inc_hinge huv (1/2)
  unfold peak
  constructor <;> linarith

theorem perturb_band {x t : ℝ} (hx : x ≤ 1/4) (ht : t ∈ Icc (0:ℝ) 1) :
    InBand (perturb x t) := by
  intro u v huv
  have hi := inc_anti huv (show x ≤ 1/2 by linarith)
  have hj := inc_anti huv (show 1/2 ≤ 1-x by linarith)
  have hk := (inc_hinge huv x).2
  have hm := (inc_hinge huv (1-x)).1
  have hn := mul_le_mul_of_nonneg_right ht.2 hm
  have hp := mul_nonneg ht.1 hm
  unfold perturb spline
  constructor <;> linarith

theorem peak_variance : variance peak = 37/192 := by
  have hk := fixedKnots (x := 0) le_rfl (by norm_num)
  rw [peak_as_spline 0]
  unfold variance
  rw [second_eq hk, mean_eq hk]
  unfold pieceSum R P
  norm_num

theorem peak_deficit_eq {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1/4) (t : ℝ) :
    gap peak - gap (perturb x t) = x^2 * (1+t)/2 := by
  have hk := fixedKnots h0 hx
  rw [peak_as_spline x]
  unfold gap perturb
  rw [mean_eq hk, mean_eq hk]
  unfold spline hinge
  rw [max_eq_right (by linarith : 0 ≤ 1/2 - x),
      max_eq_left (by linarith : 1/2 - (1-x) ≤ 0)]
  unfold pieceSum P
  ring

theorem peak_distance_eq {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1/4) (t : ℝ) :
    centeredDistSq (perturb x t) peak = x^3 * ((1+t^2)/3 - x*(1+t)^2/4) := by
  have hk := fixedKnots h0 hx
  have he : (fun u => perturb x t u - peak u) = spline x (1/2) (1-x) 1 (-1) 0 (-t) := by
    funext u
    unfold perturb peak spline
    ring
  unfold centeredDistSq variance
  rw [he, second_eq hk, mean_eq hk]
  unfold pieceSum R P
  ring

def peakChange (x t : ℝ) := 5/8 - 7*t/8 + x*(2*t+t^2)/3 - x^2*(1+t)^2/4

theorem peak_variance_change {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1/4) (t : ℝ) :
    variance (perturb x t) - variance peak = x^2 * peakChange x t := by
  have hk := fixedKnots h0 hx
  rw [peak_variance]
  unfold variance perturb
  rw [second_eq hk, mean_eq hk]
  unfold pieceSum R P peakChange
  ring

theorem peak_root {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1/4) :
    ∃ t ∈ Icc (0:ℝ) 1, peakChange x t = 0 := by
  have hc : Continuous (peakChange x) := by
    unfold peakChange
    fun_prop
  have hl : 0 ≤ peakChange x 0 := by
    have hx2 : x^2 ≤ 1/16 := by nlinarith
    unfold peakChange
    linarith
  have hr : peakChange x 1 ≤ 0 := by
    unfold peakChange
    linarith [sq_nonneg x]
  exact intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn
    (show (0:ℝ) ∈ Icc (peakChange x 1) (peakChange x 0) from ⟨hr, hl⟩)

/-- For the single reference at variance 37/192 the deficit is of order x²
and the squared centered distance is of order x³. -/
theorem fixed_peak (x : ℝ) (h0 : 0 < x) (hx : x ≤ 1/4) :
    ∃ t ∈ Icc (0:ℝ) 1, InBand peak ∧ InBand (perturb x t) ∧
      variance (perturb x t) = variance peak ∧ variance peak = 37/192 ∧
      gap peak - gap (perturb x t) ∈ Icc (x^2/2) (x^2) ∧
      centeredDistSq (perturb x t) peak ∈ Icc (x^3/12) (2*x^3/3) := by
  obtain ⟨t, ht, he⟩ := peak_root h0 hx
  refine ⟨t, ht, peak_band, perturb_band hx ht, ?_, peak_variance, ?_, ?_⟩
  · apply sub_eq_zero.mp
    rw [peak_variance_change h0.le hx, he, mul_zero]
  · rw [peak_deficit_eq h0.le hx]
    constructor
    · linarith [mul_nonneg (sq_nonneg x) ht.1]
    · linarith [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg x)]
  · rw [peak_distance_eq h0.le hx]
    have h3 : 0 ≤ x^3 := by positivity
    have h1 : (1+t)^2 ≤ 4 := by nlinarith [ht.1,ht.2]
    have h2 : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
    have hl : 1/12 ≤ (1+t^2)/3-x*(1+t)^2/4 := by
      linarith [sq_nonneg t, mul_le_mul_of_nonneg_left h1 h0.le]
    have hr : (1+t^2)/3-x*(1+t)^2/4 ≤ 2/3 := by
      linarith [mul_nonneg h0.le (sq_nonneg (1+t))]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hl h3]
    · linarith [mul_le_mul_of_nonneg_left hr h3]

end Switch
