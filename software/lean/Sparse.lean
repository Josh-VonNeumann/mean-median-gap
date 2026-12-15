import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance matching and failure of higher powers in the sparse construction

Replace a jump of size a at rank 1-e by a jump ka at rank e. The rest of
the profile stays unchanged. L and R are the two scalar covariances of the
rest with unit steps at e and 1-e. The results start from the covariance
formulas. The identification of these series with laws of infinite profiles
remains an analytic input.
-/

noncomputable section
open Set Filter Real
open scoped Topology
namespace Sparse

/-- Variance of the unchanged part, plus one jump of size b. -/
def variance (v e T b : ℝ) : ℝ := v + 2 * b * T + b ^ 2 * e * (1 - e)

/-- Squared distance between centered profiles from the step kernel.
The jumps have common diagonal entry e(1-e) and cross entry e². -/
def distanceSq (e a k : ℝ) : ℝ :=
  a ^ 2 * ((1 + k ^ 2) * e * (1 - e) - 2 * k * e ^ 2)

/-- Loss of the contrast, whose rank coefficients here are e and -e. -/
def deficit (e a k : ℝ) : ℝ := (1 + k) * e * a

/-- The two scalar rank identities used in the construction. -/
theorem kernel_formulas {e : ℝ} (he : e ≤ 1 / 4) (a k : ℝ) :
    let K := fun t s : ℝ => min t s - t * s
    K e e = e * (1 - e) ∧ K (1 - e) (1 - e) = e * (1 - e) ∧
    distanceSq e a k =
      (k * a) ^ 2 * K e e + a ^ 2 * K (1 - e) (1 - e) -
        2 * (k * a) * a * K e (1 - e) := by
  dsimp only
  rw [min_self, min_self, min_eq_left (show e ≤ 1 - e by linarith)]
  unfold distanceSq
  exact ⟨by ring, by ring, by ring⟩

variable {e a L R k : ℝ}

/-- Exact variance matching, with a cap of twice the deleted jump. -/
theorem match_variance (v : ℝ) (he : 0 < e) (he' : e ≤ 1 / 4)
    (ha : 0 < a) (hL : 0 ≤ L) (hLR : L ≤ R) (hR : R ≤ e * a) :
    ∃ k ∈ Icc (1 : ℝ) 2, variance v e L (k * a) = variance v e R a := by
  have hc : ContinuousOn (fun k => variance v e L (k * a)) (Icc (1 : ℝ) 2) := by
    unfold variance
    fun_prop
  have hlo : variance v e L (1 * a) ≤ variance v e R a := by
    unfold variance
    linarith only [mul_le_mul_of_nonneg_left hLR ha.le]
  have hhi : variance v e R a ≤ variance v e L (2 * a) := by
    have haux : 0 ≤ a ^ 2 * e * (1 - 3 * e) :=
      mul_nonneg (by positivity) (by linarith)
    unfold variance
    linarith only [haux, mul_le_mul_of_nonneg_left hR ha.le, mul_nonneg ha.le hL]
  exact intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
    (show variance v e R a ∈ Icc (variance v e L (1 * a)) (variance v e L (2 * a))
      from ⟨hlo, hhi⟩)

/-- A quantitative bound on how little the matching factor differs from one. -/
theorem root_bound (v : ℝ) (he : 0 < e) (he' : e ≤ 1 / 4)
    (ha : 0 < a) (hL : 0 ≤ L) (hk : 1 ≤ k)
    (hv : variance v e L (k * a) = variance v e R a) :
    (k - 1) * e * a ≤ 2 * R := by
  have aux : 0 ≤ a ^ 2 * e * ((k - 1) ^ 2 * (1 - e) + (k - 1) * (1 - 2 * e)) :=
    mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (sq_nonneg _) (by linarith))
      (mul_nonneg (by linarith) (by linarith)))
  have hkL : 0 ≤ k * a * L := mul_nonneg (mul_nonneg (by linarith) ha.le) hL
  apply le_of_mul_le_mul_left _ ha
  unfold variance at hv
  linarith only [hv, aux, hkL]

/-- Uniform estimates hold for every feasible multiplier in [1,2]. -/
theorem comparison (he : 0 < e) (he' : e ≤ 1 / 4) (ha : 0 < a)
    (hk : k ∈ Icc (1 : ℝ) 2) :
    deficit e a k ∈ Icc (2 * e * a) (3 * e * a) ∧
      distanceSq e a k ∈ Icc (e * a ^ 2) (5 * e * a ^ 2) := by
  obtain ⟨hk₁, hk₂⟩ := hk
  have hka : 0 ≤ k := by linarith
  have aux : 1 ≤ (1 + k ^ 2) * (1 - e) - 2 * k * e := by
    have h0 : 2 * (1 / 2 : ℝ) ≤ (1 + k ^ 2) * (1 - 2 * e) :=
      mul_le_mul (by nlinarith) (by linarith) (by norm_num) (by positivity)
    linarith only [h0, mul_nonneg he.le (sq_nonneg (k - 1))]
  have aux' : (1 + k ^ 2) * (1 - e) - 2 * k * e ≤ 5 := by
    have hh : 1 + k ^ 2 ≤ 5 := by nlinarith
    linarith only [hh, mul_nonneg he.le (sq_nonneg (k + 1))]
  have ha₂ := mul_nonneg he.le (sq_nonneg a)
  have hea := mul_nonneg he.le ha.le
  unfold distanceSq deficit
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith only [mul_le_mul_of_nonneg_right hk₁ hea]
  · linarith only [mul_le_mul_of_nonneg_right hk₂ hea]
  · linarith only [mul_le_mul_of_nonneg_left aux ha₂]
  · linarith only [mul_le_mul_of_nonneg_left aux' ha₂]

/-- Exponential coordinates for the sparse construction. -/
def rank (p t : ℝ) : ℝ := exp (-(p * t))
def jump (n : ℕ) (t : ℝ) : ℝ := exp t / (n : ℝ) ^ 2

/-- For every fixed positive ρ, the factor exp(ρtₙ) dominates the quadratic
penalty whenever tₙ ≥ n eventually. -/
theorem dominates {ρ : ℝ} (hρ : 0 < ρ) (K : ℝ) {t : ℕ → ℝ}
    (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ t n) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ) ^ 2 < exp (ρ * t n) := by
  have htop : Tendsto (fun n : ℕ => ρ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  have hdom := ((Real.tendsto_exp_div_pow_atTop 2).comp htop).eventually
    (eventually_gt_atTop (K / ρ ^ 2))
  filter_upwards [hdom, ht, eventually_gt_atTop 0] with n hd htn hn
  change K / ρ ^ 2 < exp (ρ * (n : ℝ)) / (ρ * (n : ℝ)) ^ 2 at hd
  have hd' := (lt_div_iff₀ (by positivity : 0 < (ρ * (n : ℝ)) ^ 2)).mp hd
  rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')] at hd'
  exact hd'.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htn hρ.le))

/-- Bounds on the basic rank and moment scales. -/
theorem rank_jump_bounds (p t : ℝ) {n : ℕ} (hn : 0 < n) :
    rank p t * jump n t ≤ exp (-((p - 1) * t)) ∧
    exp ((1 - p / 2) * t) / (n : ℝ) ^ 2 ≤ Real.sqrt (rank p t * jump n t ^ 2) := by
  unfold rank jump
  constructor
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [← mul_div_assoc, ← Real.exp_add, show -(p * t) + t = -((p - 1) * t) by ring]
    exact div_le_self (Real.exp_pos _).le (one_le_pow₀ hn')
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_pow, ← mul_div_assoc, sq (exp _), ← Real.exp_add,
      sq (exp _), ← Real.exp_add, ← Real.exp_add]
    exact le_of_eq (by ring_nf)

/-- A deterministic lower bound ruling out a proposed power. -/
theorem obstruction {p t C slope : ℝ} {n : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hl : 0 ≤ slope)
    (hdom : C * 3 ^ slope * (n : ℝ) ^ 2 < exp (((p - 1) * slope + 1 - p / 2) * t))
    (hgap : 0 < deficit (rank p t) (jump n t) k)
    (hsmall : deficit (rank p t) (jump n t) k ≤ 3 * rank p t * jump n t)
    (hdist : rank p t * jump n t ^ 2 ≤ distanceSq (rank p t) (jump n t) k) :
    C * deficit (rank p t) (jump n t) k ^ slope <
      Real.sqrt (distanceSq (rank p t) (jump n t) k) := by
  obtain ⟨hr, hs⟩ := rank_jump_bounds p t hn
  rw [mul_assoc] at hsmall
  have hd := hsmall.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  have hh := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hgap.le hd hl) hC.le
  refine lt_of_le_of_lt hh (lt_of_lt_of_le ?_ (hs.trans (Real.sqrt_le_sqrt hdist)))
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Real.exp_pos _).le, ← Real.exp_mul]
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr
  have h := mul_lt_mul_of_pos_right hdom (exp_pos (-((p - 1) * t) * slope))
  rw [← Real.exp_add, show ((p - 1) * slope + 1 - p / 2) * t + -((p - 1) * t) * slope =
    (1 - p / 2) * t by ring] at h
  convert h using 1
  ring

/-- A sequence statement with a single fixed family of background covariances.
The small-interaction hypothesis is independent of all three parameters C, slope, ε.
It suffices that Rₙ ≤ eₙaₙ eventually. No rate of convergence of Rₙ/(eₙaₙ)
to zero is needed. -/
theorem no_higher_power {p : ℝ} (hp : 2 ≤ p) (t v L R : ℕ → ℝ)
    (ht : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ t n)
    (hcov : ∀ᶠ n : ℕ in atTop, 0 ≤ L n ∧ L n ≤ R n ∧
      R n ≤ rank p (t n) * jump n (t n))
    (C slope ε : ℝ) (hC : 0 < C) (hl : (p - 2) / (2 * p - 2) < slope) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let e := rank p (t n)
      let a := jump n (t n)
      ∃ k ∈ Icc (1 : ℝ) 2, variance (v n) e (L n) (k * a) = variance (v n) e (R n) a ∧
        deficit e a k ∈ Ioo (0 : ℝ) ε ∧ C * deficit e a k ^ slope < Real.sqrt (distanceSq e a k) := by
  have hden : 0 < 2 * p - 2 := by linarith
  have hl0 : 0 < slope := lt_of_le_of_lt (div_nonneg (by linarith) hden.le) hl
  have hρ : 0 < (p - 1) * slope + 1 - p / 2 := by
    linarith only [(div_lt_iff₀ hden).mp hl]
  have htop : Tendsto t atTop atTop :=
    tendsto_atTop_mono' atTop ht tendsto_natCast_atTop_atTop
  have hsmall (b x : ℝ) (hb : 0 < b) (hx : 0 < x) :
      ∀ᶠ n : ℕ in atTop, exp (-(b * t n)) < x :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (htop.const_mul_atTop hb)).eventually
      (gt_mem_nhds hx)
  filter_upwards [hcov, eventually_gt_atTop 0, dominates hρ (C * 3 ^ slope) ht,
    hsmall p (1 / 4) (by linarith) (by norm_num),
    hsmall (p - 1) (ε / 3) (by linarith) (by positivity)] with n hc hn hdom he' hgap
  obtain ⟨hL, hLR, hR⟩ := hc
  have he : 0 < rank p (t n) := exp_pos _
  have ha : 0 < jump n (t n) := by unfold jump; positivity
  obtain ⟨k, hk, hv⟩ := match_variance (v n) he he'.le ha hL hLR hR
  obtain ⟨⟨hd, hd'⟩, hs, _⟩ := comparison he he'.le ha hk
  have hpos := lt_of_lt_of_le (by positivity) hd
  refine ⟨k, hk, hv, ⟨hpos, ?_⟩, obstruction hn hC hl0.le hdom hpos hd' hs⟩
  rw [mul_assoc] at hd'
  linarith only [hd', (rank_jump_bounds p (t n) hn).1, hgap]

/-- The rank in the paper is exp(-p * time n) = 2^(-p(n+1)²).
The index zero is harmless because jump 0 t = 0 in Lean. -/
def time (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2 * log 2

def kernel (x y : ℝ) : ℝ := min x y - x * y

/-- Off-diagonal contribution to the background potential at rank x. -/
def interaction (p x : ℝ) (n j : ℕ) : ℝ :=
  if j = n then 0 else kernel x (1 - rank p (time j)) * jump j (time j)

/-- The covariances with the profile from which jump n has been deleted. -/
def left (p : ℝ) (n : ℕ) : ℝ := ∑' j, interaction p (rank p (time n)) n j
def right (p : ℝ) (n : ℕ) : ℝ := ∑' j, interaction p (1 - rank p (time n)) n j

theorem log_two : (1 : ℝ) / 2 ≤ log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  linarith

theorem time_ge (n : ℕ) : (n : ℝ) ≤ time n := by
  unfold time
  nlinarith [mul_le_mul_of_nonneg_left log_two (sq_nonneg ((n : ℝ) + 1))]

theorem separated {j n : ℕ} (h : j < n) : time j + (n : ℝ) / 2 ≤ time n := by
  have h' : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
  have haux : ((j : ℝ) + 1) ^ 2 + (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) h' 2
    nlinarith
  unfold time
  linarith only [mul_le_mul_of_nonneg_right haux (by linarith [log_two] : 0 ≤ log 2),
    mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg n)]

theorem rank_small {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : rank p (time n) ≤ 1 / 2 := by
  have ht : log 2 ≤ time n := by
    unfold time
    exact le_mul_of_one_le_left (by linarith [log_two])
      (one_le_pow₀ (by simp))
  calc
    _ ≤ exp (-log 2) := by
      apply Real.exp_le_exp.mpr
      have ht0 : 0 ≤ time n := by linarith [log_two]
      linarith [mul_le_mul_of_nonneg_right hp ht0]
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

theorem kernel_comparison {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) :
    0 ≤ kernel x (1 - y) ∧ kernel x (1 - y) ≤ kernel (1 - x) (1 - y) ∧
      kernel (1 - x) (1 - y) ≤ x ∧ kernel (1 - x) (1 - y) ≤ y := by
  unfold kernel
  rw [min_eq_left (show x ≤ 1 - y by linarith)]
  have h0 := mul_nonneg hx hy
  refine ⟨by linarith only [h0], ?_, ?_, ?_⟩
  · rw [le_sub_iff_add_le, le_min_iff]
    constructor
    · linarith only [mul_nonneg hy (show 0 ≤ 1 - 2 * x by linarith)]
    · linarith only [mul_nonneg hx (show 0 ≤ 1 - 2 * y by linarith)]
  · linarith only [min_le_right (1 - x) (1 - y), h0]
  · linarith only [min_le_left (1 - x) (1 - y), h0]

/-- A single summable bound treats earlier and later ranks at once. -/
theorem interaction_bounds {p : ℝ} (hp : 2 ≤ p) (n j : ℕ) :
    0 ≤ interaction p (rank p (time n)) n j ∧
    interaction p (rank p (time n)) n j ≤ interaction p (1 - rank p (time n)) n j ∧
    interaction p (1 - rank p (time n)) n j ≤
      exp (-((p - 1) * time n) - (n : ℝ) / 2) * (1 / (j : ℝ) ^ 2) := by
  unfold interaction
  by_cases h : j = n
  · rw [if_pos h, if_pos h]
    exact ⟨le_rfl, le_rfl, by positivity⟩
  rw [if_neg h, if_neg h]
  have he (i : ℕ) : 0 ≤ rank p (time i) := (Real.exp_pos _).le
  obtain ⟨h0,h1,h2,h3⟩ := kernel_comparison (he n) (rank_small hp n) (he j) (rank_small hp j)
  have ha : 0 ≤ jump j (time j) := by unfold jump; positivity
  refine ⟨mul_nonneg h0 ha, mul_le_mul_of_nonneg_right h1 ha, ?_⟩
  rcases lt_or_gt_of_ne h with hj | hj
  · apply le_trans (mul_le_mul_of_nonneg_right h2 ha)
    unfold jump rank
    rw [← mul_div_assoc, ← Real.exp_add, ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact Real.exp_le_exp.mpr (by linarith only [separated hj])
  · apply le_trans (mul_le_mul_of_nonneg_right h3 ha)
    unfold jump rank
    rw [← mul_div_assoc, ← Real.exp_add, ← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hnj : (n : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hsep : (n : ℝ) / 2 ≤ time j - time n := by linarith [separated hj]
    have hz : 0 ≤ time j - time n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    apply Real.exp_le_exp.mpr
    linarith only [hsep, mul_le_mul_of_nonneg_right hp hz]

/-- The sum controlling the Lᵖ norm of the upper profile converges. -/
theorem jump_norm_summable {p : ℝ} (hp : 2 ≤ p) :
    Summable (fun n : ℕ => jump n (time n) * rank p (time n) ^ (1 / p)) := by
  have hp' : p ≠ 0 := by linarith
  apply (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).congr
  intro n
  unfold jump rank
  rw [← Real.exp_mul, div_mul_eq_mul_div, ← Real.exp_add,
    show time n + -(p * time n) * (1 / p) = 0 by field_simp; ring,
    Real.exp_zero]

/-- Both interactions converge absolutely, with an explicit common bound. -/
theorem background_bound {p : ℝ} (hp : 2 ≤ p) (n : ℕ) :
    Summable (interaction p (rank p (time n)) n) ∧
    Summable (interaction p (1 - rank p (time n)) n) ∧
    0 ≤ left p n ∧ left p n ≤ right p n ∧
    right p n ≤ exp (-((p - 1) * time n) - (n : ℝ) / 2) * (∑' j : ℕ, 1 / (j : ℝ) ^ 2) := by
  have hw := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left
    (exp (-((p - 1) * time n) - (n : ℝ) / 2))
  have hb := interaction_bounds hp n
  have hr := Summable.of_nonneg_of_le (fun j => (hb j).1.trans (hb j).2.1)
    (fun j => (hb j).2.2) hw
  have hl := Summable.of_nonneg_of_le (fun j => (hb j).1) (fun j => (hb j).2.1) hr
  refine ⟨hl, hr, tsum_nonneg (fun j => (hb j).1),
    Summable.tsum_le_tsum (fun j => (hb j).2.1) hl hr, ?_⟩
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun j => (hb j).2.2) hr hw

/-- Rₙ = o(eₙaₙ), with the preceding left-to-right comparison. -/
theorem off_diagonal {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ left p n ∧ left p n ≤ right p n ∧
      right p n ≤ δ * (rank p (time n) * jump n (time n)) := by
  let K := ∑' j : ℕ, 1 / (j : ℝ) ^ 2
  have hg := dominates (by norm_num : (0 : ℝ) < 1 / 2) (K / δ)
    (t := fun n : ℕ => (n : ℝ)) (Eventually.of_forall (fun _ => le_rfl))
  filter_upwards [hg, eventually_gt_atTop 0] with n hg' hn
  obtain ⟨_, _, hl, hlr, hr⟩ := background_bound hp n
  refine ⟨hl, hlr, hr.trans ?_⟩
  change exp (-((p - 1) * time n) - (n : ℝ) / 2) * K ≤ _
  change K / δ * (n : ℝ) ^ 2 < exp (1 / 2 * (n : ℝ)) at hg'
  rw [div_mul_eq_mul_div] at hg'
  have hh := (div_lt_iff₀ hδ).mp hg'
  unfold rank jump
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)).mpr
  have he := mul_le_mul_of_nonneg_left hh.le
    (exp_pos (-((p - 1) * time n) - (n : ℝ) / 2)).le
  rw [← mul_assoc _ (exp _) δ, ← Real.exp_add,
    show -((p - 1) * time n) - (n : ℝ) / 2 + 1 / 2 * (n : ℝ) =
      -(p * time n) + time n by ring, Real.exp_add] at he
  convert he using 1 <;> ring

/-- The concrete sequence violates every higher power at arbitrarily small
positive deficit, with exact variance equality. The scalar v n is the variance
of the unchanged part. This statement holds for any choice of these values. -/
theorem sparse_sharpness {p : ℝ} (hp : 2 ≤ p) (v : ℕ → ℝ)
    (C slope ε : ℝ) (hC : 0 < C) (hl : (p - 2) / (2 * p - 2) < slope) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let e := rank p (time n)
      let a := jump n (time n)
      ∃ k ∈ Icc (1 : ℝ) 2, variance (v n) e (left p n) (k * a) = variance (v n) e (right p n) a ∧
        deficit e a k ∈ Ioo (0 : ℝ) ε ∧ C * deficit e a k ^ slope < Real.sqrt (distanceSq e a k) := by
  apply no_higher_power hp time v (left p) (right p) (Eventually.of_forall time_ge) _ C slope ε hC hl hε
  simpa only [one_mul] using off_diagonal hp zero_lt_one

/-- Entries of the reference covariance matrix, including both jump sizes. -/
def entry (p : ℝ) (i j : ℕ) : ℝ :=
  jump i (time i) * (kernel (1 - rank p (time i)) (1 - rank p (time j)) * jump j (time j))

def reference (p : ℝ) : ℝ := ∑' i, ∑' j, entry p i j

def removed (p : ℝ) (n : ℕ) : ℝ :=
  ∑' i, if i = n then 0 else ∑' j, if j = n then 0 else entry p i j

theorem entry_bound {p : ℝ} (hp : 2 ≤ p) (i j : ℕ) :
    0 ≤ entry p i j ∧ entry p i j ≤ 1 / (i : ℝ) ^ 2 * (1 / (j : ℝ) ^ 2) := by
  have he (k : ℕ) : 0 ≤ rank p (time k) := (exp_pos _).le
  have ha (k : ℕ) : 0 ≤ jump k (time k) := by unfold jump; positivity
  have ht (k : ℕ) : 0 ≤ time k := (Nat.cast_nonneg k).trans (time_ge k)
  obtain ⟨h0,h1,h2,h3⟩ := kernel_comparison (he i) (rank_small hp i) (he j) (rank_small hp j)
  unfold entry
  refine ⟨mul_nonneg (ha i) (mul_nonneg (h0.trans h1) (ha j)), ?_⟩
  have aux (k : ℕ) (hh : time i + time j ≤ p * time k) :
      jump i (time i) * (rank p (time k) * jump j (time j)) ≤
        1 / (i : ℝ) ^ 2 * (1 / (j : ℝ) ^ 2) := by
    unfold jump rank
    rw [← mul_div_assoc, div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, one_mul]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (by positivity)
  rcases le_total (time i) (time j) with hij|hij
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (ha j)) (ha i)).trans
      (aux j (by linarith [mul_le_mul_of_nonneg_right hp (ht j)]))
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (ha j)) (ha i)).trans
      (aux i (by linarith [mul_le_mul_of_nonneg_right hp (ht i)]))

theorem entry_summable {p : ℝ} (hp : 2 ≤ p) :
    (∀ i, Summable (entry p i)) ∧ Summable (fun i => ∑' j, entry p i j) := by
  have hw := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))
  let w : ℕ → ℝ := fun i => 1 / (i : ℝ) ^ 2
  have hrows (i : ℕ) : Summable (entry p i) :=
    Summable.of_nonneg_of_le (fun j => (entry_bound hp i j).1)
      (fun j => (entry_bound hp i j).2) (hw.mul_left (w i))
  have hrow (i : ℕ) : ∑' j, entry p i j ≤ w i * (∑' j, w j) := by
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun j => (entry_bound hp i j).2) (hrows i) (hw.mul_left (w i))
  exact ⟨hrows, Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun j =>
    (entry_bound hp i j).1)) hrow (hw.mul_right (∑' j, w j))⟩

/-- Deleting a row and column and adding the jump back restores the very
same convergent quadratic form for every n. -/
theorem common_variance {p : ℝ} (hp : 2 ≤ p) (n : ℕ) :
    variance (removed p n) (rank p (time n)) (right p n) (jump n (time n)) = reference p := by
  obtain ⟨hrows, hsum⟩ := entry_summable hp
  let b := jump n (time n)
  let e := rank p (time n)
  let r := fun i => ∑' j, entry p i j
  let E := fun i => if i = n then 0 else r i
  let F := fun i => b * interaction p (1 - e) n i
  have hE : Summable E := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsum
    · intro i
      unfold E r
      split
      · exact le_rfl
      · exact tsum_nonneg (fun j => (entry_bound hp i j).1)
    · intro i
      unfold E r
      split
      · exact tsum_nonneg (fun j => (entry_bound hp i j).1)
      · exact le_rfl
  have hF : Summable F := (background_bound hp n).2.1.mul_left b
  have hsumF : ∑' i, F i = b * right p n := tsum_mul_left
  have hmain : removed p n = ∑' i, (E i - F i) := by
    apply tsum_congr
    intro i
    unfold E F interaction
    by_cases hi : i = n
    · simp [hi]
    rw [if_neg hi, if_neg hi, if_neg hi]
    unfold r
    rw [(hrows i).tsum_eq_add_tsum_ite n]
    have hsym : entry p i n =
        b * (kernel (1 - e) (1 - rank p (time i)) * jump i (time i)) := by
      unfold entry b e kernel
      rw [min_comm]
      ring
    rw [hsym]
    ring
  rw [hE.tsum_sub hF, hsumF] at hmain
  have hrow : r n = b ^ 2 * e * (1 - e) + b * right p n := by
    unfold r
    rw [(hrows n).tsum_eq_add_tsum_ite n, ← hsumF]
    congr 1
    · unfold entry b e kernel
      rw [min_self]
      ring
    · apply tsum_congr
      intro j
      unfold F interaction
      split
      · simp
      · rfl
  have htotal : reference p = r n + ∑' i, E i := hsum.tsum_eq_add_tsum_ite n
  rw [htotal, hrow, hmain]
  change variance _ e _ b = _
  unfold variance
  ring

/-- A fixed quadratic form, independent of n and of all three test parameters.
The remaining step for the probability statement is the analytic identification
of the covariance, distance and deficit formulas for the infinite profiles. -/
theorem fixed_variance_sharpness {p : ℝ} (hp : 2 ≤ p)
    (C slope ε : ℝ) (hC : 0 < C) (hl : (p - 2) / (2 * p - 2) < slope) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let e := rank p (time n)
      let a := jump n (time n)
      ∃ k ∈ Icc (1 : ℝ) 2, variance (removed p n) e (left p n) (k * a) = reference p ∧
        deficit e a k ∈ Ioo (0 : ℝ) ε ∧ C * deficit e a k ^ slope < Real.sqrt (distanceSq e a k) := by
  filter_upwards [sparse_sharpness hp (removed p) C slope ε hC hl hε] with n hn
  obtain ⟨k,hk,hv,hgap,hbad⟩ := hn
  exact ⟨k, hk, hv.trans (common_variance hp n), hgap, hbad⟩

end Sparse
