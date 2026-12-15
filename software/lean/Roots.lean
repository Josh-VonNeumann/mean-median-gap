import CancDivide
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance matching by interval perturbations

Both root arguments in Section 3.2 use the actual potential of a sum
of slopes, allowed to vary with the trial parameter. The caller supplies
the slope bounds and continuity of the scalar variance pairing. The signs
at the endpoints, exact root, size and gap estimates are derived here.
-/

noncomputable section
open MeasureTheory Set Gram Canc

namespace Roots

/-- Bounds on the sum of the two slopes. -/
structure Band (A B : ℝ) (S : ℝ → ℝ) : Prop where
  integrable : Integrable S μ
  lo : ∀ᵐ t ∂μ, 2*A ≤ S t
  hi : ∀ᵐ t ∂μ, S t ≤ 2*B

variable {A B : ℝ} {S : ℝ → ℝ}

/-- The integral of the potential over one interval of slope change. -/
def mass (S : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, pot S t

private theorem integral_pot {a b : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (pot S) volume a b := by
  have h : LipschitzOnWith ⟨B,hB⟩ (pot S) (Icc (0:ℝ) 1) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    exact pot_lip hA hS.integrable hS.lo hS.hi hx hy
  exact ContinuousOn.intervalIntegrable_of_Icc hab
    (h.continuousOn.mono (Icc_subset_Icc ha hb))

private theorem int_affine (a b u v : ℝ) :
    (∫ t in a..b, u*t + v) = (u/2 * b^2 + v*b) - (u/2 * a^2 + v*a) := by
  have hc : Continuous (fun t : ℝ => u*t + v) :=
    (continuous_const.mul continuous_id).add continuous_const
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => u/2 * t^2 + v*t) ?_
    (hc.intervalIntegrable a b)
  intro t _
  convert (((hasDerivAt_pow 2 t).const_mul (u/2)).add
    ((hasDerivAt_id' t).const_mul v)) using 1
  norm_num
  ring

/-- Integrated comparison on any subinterval of the unit interval. -/
private theorem sandwich {a b u v w y : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (bounds : ∀ t ∈ Icc a b, u*t+v ≤ pot S t ∧ pot S t ≤ w*t+y) :
    (u/2 * b^2 + v*b) - (u/2 * a^2 + v*a) ≤ mass S a b ∧
    mass S a b ≤ (w/2 * b^2 + y*b) - (w/2 * a^2 + y*a) := by
  have hi := integral_pot hA hB hS ha hab hb
  have aff (k r : ℝ) : IntervalIntegrable (fun t => k*t+r) volume a b :=
    ((continuous_const.mul continuous_id).add continuous_const).intervalIntegrable a b
  rw [← int_affine, ← int_affine, mass]
  exact ⟨intervalIntegral.integral_mono_on hab (aff u v) hi (fun t ht => (bounds t ht).1),
    intervalIntegral.integral_mono_on hab hi (aff w y) (fun t ht => (bounds t ht).2)⟩

/-- At rank zero the contribution is quadratic in the interval length. -/
theorem gain_bounds {s : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    A*s^2/4 ≤ mass S 0 s ∧ mass S 0 s ≤ B*s^2/2 := by
  have hs1 : s ≤ 1 := by linarith
  have h := sandwich (u := A/2) (v := 0) (w := B) (y := 0)
    hA hB hS le_rfl hs hs1 (by
      intro t ht
      obtain ⟨hlo,hhi⟩ := pot_bounds hA hS.integrable hS.lo hS.hi
        (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.trans hs1⟩)
      constructor
      · refine le_trans ?_ hlo
        linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-t by linarith [ht.2])
          (mul_nonneg hA.le ht.1)]
      · refine le_trans hhi ?_
        linarith only [mul_nonneg (mul_nonneg hB ht.1) ht.1])
  constructor <;> linarith only [h.1,h.2]

/-- Bounds on the interval removed immediately to the left of the switch. -/
theorem loss_bounds {q l η : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (hq : 0 ≤ q) (hl : 0 ≤ l) (hη : 0 ≤ η) (hfit : η ≤ 1-q-l) :
    A*η*(q*l+l^2/2) ≤ mass S (1-q-l) (1-q) ∧
    mass S (1-q-l) (1-q) ≤ B*(q*l+l^2/2) := by
  have h := sandwich (u := -(A*η)) (v := A*η) (w := -B) (y := B)
    hA hB hS (hη.trans hfit) (sub_le_self _ hl) (sub_le_self _ hq) (by
      intro t ht
      have ht1 := ht.2.trans (sub_le_self 1 hq)
      obtain ⟨hlo,hhi⟩ := pot_bounds hA hS.integrable hS.lo hS.hi
        (show t ∈ Icc (0:ℝ) 1 from ⟨(hη.trans hfit).trans ht.1,ht1⟩)
      constructor
      · refine le_trans ?_ hlo
        linarith only [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hfit.trans ht.1) hA.le) (sub_nonneg.mpr ht1)]
      · refine le_trans hhi ?_
        linarith only [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht1 hB) (sub_nonneg.mpr ht1)])
  constructor <;> linarith only [h.1,h.2]

/-- Quantitative control of the chosen deletion length. Here s = sqrt(d₀). -/
theorem deleted_weight {s q k l : ℝ} (hs : 0 < s) (hq : 0 ≤ q)
    (hk : 0 < k) (hk1 : k ≤ 1) (hlen : l = k*s^2/(q+s)) :
    0 < l ∧ l ≤ k*s ∧ k^2*s^2/2 ≤ q*l + l^2/2 ∧ q*l + l^2/2 ≤ k*s^2 := by
  have hp : 0 < l := by rw [hlen]; positivity
  have heq : l*(q+s) = k*s^2 := (eq_div_iff (by positivity : q+s ≠ 0)).mp hlen
  have hu : l ≤ k*s := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [heq, mul_nonneg hq hp.le]
  refine ⟨hp,hu,?_,?_⟩
  · linarith only [sq_nonneg (l-k*s), congrArg (fun t : ℝ => k*t) heq,
      mul_nonneg (sub_nonneg.mpr hk1) (mul_nonneg hq hp.le)]
  · have hls := hu.trans (mul_le_of_le_one_left hs.le hk1)
    linarith only [heq, mul_le_mul_of_nonneg_left hls hp.le, sq_nonneg l]

/-- Endpoint bracket, quantitative separation from zero and the exact gap budget.
The normalization in this statement is s² = min(δ,z), k = κ_c. -/
theorem endpoint_root {s q k l η : ℝ} (T : ℝ → ℝ → ℝ)
    (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) (hs' : s ≤ 1/2) (hq : 0 ≤ q)
    (hη : 0 < η) (hfit : η ≤ 1-q-l) (hk : 0 < k) (hk' : k ≤ 1/2)
    (hsmall : B*k ≤ A/16) (hlen : l = k*s^2/(q+s))
    (hT : ∀ x ∈ Icc (0:ℝ) 1, Band A B (T x))
    (hc : ContinuousOn (fun x => mass (T x) 0 (x*s) - mass (T x) (1-q-l) (1-q))
      (Icc (0:ℝ) 1)) :
    ∃ x ∈ Icc (0:ℝ) 1, mass (T x) 0 (x*s) = mass (T x) (1-q-l) (1-q) ∧
      k*Real.sqrt (A/B*η) ≤ x ∧ (x*s)^2/2 + (q*l+l^2/2) ≤ s^2 := by
  obtain ⟨hl,_,hw,hw'⟩ := deleted_weight hs hq hk (by linarith) hlen
  have hg (x) (hx : x ∈ Icc (0:ℝ) 1) :=
    gain_bounds hA hB.le (hT x hx) (mul_nonneg hx.1 hs.le)
      ((mul_le_of_le_one_left hs.le hx.2).trans hs')
  have hd (x) (hx : x ∈ Icc (0:ℝ) 1) :=
    loss_bounds hA hB.le (hT x hx) hq hl.le hη.le hfit
  have hi : mass (T 0) 0 (0*s) - mass (T 0) (1-q-l) (1-q) ≤ 0 := by
    have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have hp : 0 ≤ A*η*(q*l+l^2/2) := by positivity
    linarith only [(hg 0 h₀).2,(hd 0 h₀).1,hp]
  have hf : 0 ≤ mass (T 1) 0 (1*s) - mass (T 1) (1-q-l) (1-q) := by
    have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    linarith only [(hg 1 h₁).1,(hd 1 h₁).2,mul_le_mul_of_nonneg_left hw' hB.le,
      mul_le_mul_of_nonneg_right hsmall (sq_nonneg s),mul_nonneg hA.le (sq_nonneg s)]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨hi,hf⟩)
  have he' := sub_eq_zero.mp he
  refine ⟨x,hx,he',?_,?_⟩
  · have h1 : A*η*(k^2*s^2/2) ≤ B*(x*s)^2/2 :=
      (mul_le_mul_of_nonneg_left hw (mul_nonneg hA.le hη.le)).trans
        (((hd x hx).1.trans_eq he'.symm).trans (hg x hx).2)
    have h2 : k^2*(A/B*η) ≤ x^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < B*s^2 by positivity)
      rw [show B*s^2*(k^2*(A/B*η)) = A*η*(k^2*s^2) by
        calc
          _ = (A/B*B)*η*(k^2*s^2) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hB.ne']]
      linarith only [h1]
    have h3 : (k*Real.sqrt (A/B*η))^2 ≤ x^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact h2
    exact le_of_sq_le_sq h3 hx.1
  · have hx2 := pow_le_pow_left₀ (mul_nonneg hx.1 hs.le)
      (mul_le_of_le_one_left hs.le hx.2) 2
    linarith only [hx2,hw',mul_le_mul_of_nonneg_right hk' (sq_nonneg s)]

/-- The potential integrated on the right of the switch, before cancellation. -/
theorem right_mass {q l : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (hq : q ≤ 1) (hl : 0 ≤ l) (hlq : l ≤ q) :
    0 ≤ mass S (1-q) (1-q+l) ∧ mass S (1-q) (1-q+l) ≤ B*q*l := by
  have h := sandwich (u := 0) (v := 0) (w := 0) (y := B*q)
    hA hB hS (sub_nonneg.mpr hq) (le_add_of_nonneg_right hl) (by linarith) (by
      intro t ht
      have h0 := (sub_nonneg.mpr hq).trans ht.1
      have h1 : t ≤ 1 := by linarith [ht.2]
      obtain ⟨hu,hv⟩ := pot_bounds hA hS.integrable hS.lo hS.hi
        (show t ∈ Icc (0:ℝ) 1 from ⟨h0,h1⟩)
      constructor
      · simpa using (mul_nonneg (mul_nonneg hA.le h0) (sub_nonneg.mpr h1)).trans hu
      · simp only [zero_mul,zero_add]
        exact hv.trans (mul_le_mul (mul_le_of_le_one_right hB h1)
          (show 1-t ≤ q by linarith [ht.1]) (sub_nonneg.mpr h1) hB))
  constructor <;> linarith only [h.1,h.2]

private theorem adjusted_band {u v : ℝ} (hA : 0 < A) (hS : Band A B S)
    (hu : u ∈ Ico (0:ℝ) 1) (hv : v ∈ Ico (0:ℝ) 1) (huv : u ≤ v) :
    adj S u ≤ adj S v ∧ adj S v - adj S u ≤ B*(v-u) :=
  ⟨sub_nonneg.mp ((mul_nonneg hA.le (sub_nonneg.mpr huv)).trans
    (adj_lower hA hS.integrable hS.lo hu hv huv)),
    adj_upper hS.integrable hS.hi hu hv huv⟩

private theorem revert_adj {t : ℝ} (S : ℝ → ℝ) (ht : t < 1) :
    adj S t * (1-t) = pot S t :=
  div_mul_cancel₀ _ (sub_pos.mpr ht).ne'

/-- The left interval error is at most B d times its gap weight. -/
theorem left_adjusted {q d : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (hq : 0 < q) (hd : 0 ≤ d) (hfit : 0 ≤ 1-q-d) :
    (adj S (1-q)-B*d)*(q*d+d^2/2) ≤ mass S (1-q-d) (1-q) ∧
    mass S (1-q-d) (1-q) ≤ adj S (1-q)*(q*d+d^2/2) := by
  have ht : 1-q ∈ Ico (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have h := sandwich (u := -(adj S (1-q)-B*d)) (v := adj S (1-q)-B*d)
    (w := -(adj S (1-q))) (y := adj S (1-q)) hA hB hS hfit
    (sub_le_self _ hd) ht.2.le (by
      intro t h
      have ht' : t ∈ Ico (0:ℝ) 1 := ⟨hfit.trans h.1,h.2.trans_lt ht.2⟩
      obtain ⟨ha,hb⟩ := adjusted_band hA hS ht' ht h.2
      have hc : adj S (1-q)-B*d ≤ adj S t := by
        linarith only [hb,mul_le_mul_of_nonneg_left
          (show 1-q-t ≤ d by linarith [h.1]) hB]
      rw [← revert_adj S ht'.2]
      have hx := sub_nonneg.mpr ht'.2.le
      constructor
      · linarith only [mul_le_mul_of_nonneg_right hc hx]
      · linarith only [mul_le_mul_of_nonneg_right ha hx])
  constructor <;> linarith only [h.1,h.2]

/-- The right interval error is at most B l times its gap weight. -/
theorem right_adjusted {q l : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (hq : q ≤ 1) (hl : 0 < l) (hlq : l ≤ q) :
    adj S (1-q)*(q*l-l^2/2) ≤ mass S (1-q) (1-q+l) ∧
    mass S (1-q) (1-q+l) ≤ (adj S (1-q)+B*l)*(q*l-l^2/2) := by
  have ht : 1-q ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr hq,by linarith⟩
  have h := sandwich (u := -(adj S (1-q))) (v := adj S (1-q))
    (w := -(adj S (1-q)+B*l)) (y := adj S (1-q)+B*l) hA hB hS ht.1
    (le_add_of_nonneg_right hl.le) (by linarith) (by
      intro t h
      by_cases h1 : t = 1
      · rw [h1, pot_one]
        constructor <;> linarith
      have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans h.1,lt_of_le_of_ne (by linarith [h.2]) h1⟩
      obtain ⟨ha,hb⟩ := adjusted_band hA hS ht ht' h.1
      have hc : adj S t ≤ adj S (1-q)+B*l := by
        linarith only [hb,mul_le_mul_of_nonneg_left
          (show t-(1-q) ≤ l by linarith [h.2]) hB]
      rw [← revert_adj S ht'.2]
      have hx := sub_nonneg.mpr ht'.2.le
      constructor
      · linarith only [mul_le_mul_of_nonneg_right ha hx]
      · linarith only [mul_le_mul_of_nonneg_right hc hx])
  constructor <;> linarith only [h.1,h.2]

/-- The replacement has a nonnegative gap cost. Bounding the divided
potential on each interval gives a cost proportional to q times l². -/
theorem switch_budget {q d l N δ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (hd : 0 ≤ d) (hl : 0 < l) (hlq : l < q)
    (hN : 1 ≤ N) (hdN : d ≤ N*l) (hNl : N*l ≤ q)
    (hfit : 1/2 ≤ 1-q-d) (hsmall : 4*B*q*N*(1+N)*l^2 ≤ A*δ)
    (heq : mass S (1-q) (1-q+l) = mass S (1-q-d) (1-q)) :
    (q*d+d^2/2)-(q*l-l^2/2) ∈ Icc (0:ℝ) δ := by
  have hq := hl.trans hlq
  have ht : 1-q ∈ Ico (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  obtain ⟨h₁,h₂⟩ := left_adjusted hA hB hS hq hd (by linarith)
  obtain ⟨h₃,h₄⟩ := right_adjusted hA hB hS (by linarith) hl hlq.le
  have hp : A/2 ≤ adj S (1-q) := by
    refine le_trans ?_ (adj_bounds hA hS.integrable hS.lo hS.hi ht).1
    linarith only [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-q by linarith) hA.le]
  have hn : 0 ≤ (q*d+d^2/2)-(q*l-l^2/2) := by
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ (show 0 < adj S (1-q) by linarith)
    exact (h₃.trans_eq heq).trans h₂
  refine ⟨hn,?_⟩
  have hleft : B*d*(q*d+d^2/2) ≤ B*2*q*(N*l)^2 := by
    have hqd : d ≤ q := hdN.trans hNl
    have hsq := pow_le_pow_left₀ hd hdN 2
    refine le_trans (b := B*d*(2*(q*d))) ?_ ?_
    · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB hd)
      linarith only [mul_le_mul_of_nonneg_right hqd hd, sq_nonneg d]
    · linarith only [mul_le_mul_of_nonneg_left hsq (mul_nonneg hB hq.le)]
  have hright : B*l*(q*l-l^2/2) ≤ B*q*l^2 := by
    linarith only [mul_nonneg (mul_nonneg hB hl.le) (sq_nonneg l)]
  have hN' := mul_le_mul_of_nonneg_left hN
    (show 0 ≤ B*q*l^2 by positivity)
  apply le_of_mul_le_mul_left _ hA
  have hm := mul_le_mul_of_nonneg_right hp hn
  linarith only [hm,h₁,h₄,heq,hleft,hright,hN',hsmall,
    show 0 ≤ B*q*l^2 by positivity]

/-- Exact balance by varying the length of the interval left of the
switch. The fixed positive interval always retains length l. -/
theorem switch_root {q l N δ : ℝ} (T : ℝ → ℝ → ℝ)
    (hA : 0 < A) (hB : 0 < B)
    (hl : 0 < l) (hlq : l < q) (hN : 1 ≤ N) (hNl : N*l ≤ q)
    (hfit : 1/2 ≤ 1-q-N*l) (hmax : 2*B ≤ A*N)
    (hsmall : 4*B*q*N*(1+N)*l^2 ≤ A*δ)
    (hT : ∀ x ∈ Icc (0:ℝ) N, Band A B (T x))
    (hc : ContinuousOn (fun x => mass (T x) (1-q) (1-q+l) -
      mass (T x) (1-q-x*l) (1-q)) (Icc (0:ℝ) N)) :
    ∃ x ∈ Icc (0:ℝ) N, mass (T x) (1-q) (1-q+l) = mass (T x) (1-q-x*l) (1-q) ∧
      (q*(x*l)+(x*l)^2/2)-(q*l-l^2/2) ∈ Icc (0:ℝ) δ := by
  have hN0 := zero_le_one.trans hN
  have hlN := mul_nonneg hN0 hl.le
  have hq := hl.trans hlq
  have hr (x) (hx : x ∈ Icc (0:ℝ) N) := right_mass hA hB.le (hT x hx)
    (show q ≤ 1 by linarith) hl.le hlq.le
  have hi : 0 ≤ mass (T 0) (1-q) (1-q+l) - mass (T 0) (1-q-0*l) (1-q) := by
    simpa [mass] using (hr 0 ⟨le_rfl,hN0⟩).1
  have hf : mass (T N) (1-q) (1-q+l) - mass (T N) (1-q-N*l) (1-q) ≤ 0 := by
    have h₁ : N ∈ Icc (0:ℝ) N := ⟨hN0,le_rfl⟩
    have h₂ := loss_bounds hA hB.le (hT N h₁) hq.le hlN (by norm_num) hfit
    linarith only [(hr N h₁).2,h₂.1,mul_le_mul_of_nonneg_right hmax (mul_nonneg hq.le hl.le),
      mul_nonneg hA.le (sq_nonneg (N*l))]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hN0 hc
    (show (0:ℝ) ∈ Icc _ _ from ⟨hf,hi⟩)
  have he' := sub_eq_zero.mp he
  have hxl := mul_le_mul_of_nonneg_right hx.2 hl.le
  exact ⟨x,hx,he',switch_budget hA hB.le (hT x hx) (mul_nonneg hx.1 hl.le)
    hl hlq hN hxl hNl (by linarith) hsmall he'⟩

theorem constants (η : ℝ) (hη : 0 < η) (hA : 0 < A) (hB : 0 < B) :
    ∃ k N c : ℝ, 0 < k ∧ k ≤ 1/2 ∧ k ≤ η/2 ∧ B*k ≤ A/16 ∧
      1 ≤ N ∧ 2*B ≤ A*N ∧ 0 < c ∧ N*c ≤ 1/2 ∧ 4*B*N*(1+N)*c^2 ≤ A := by
  let k := min (min (1/2) (η/2)) (A/(16*B))
  let N := 1 + 2*B/A
  have hN : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have hp : 0 < N := zero_lt_one.trans_le hN
  let c := min (1/(2*N)) (Real.sqrt (A/(4*B*N*(1+N))))
  refine ⟨k,N,c,by unfold k; positivity,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),?_,hN,?_,by unfold c; positivity,?_,?_⟩
  · have he := (le_div_iff₀ (by positivity : 0 < 16*B)).mp
      (show k ≤ A/(16*B) from min_le_right _ _)
    linarith only [he]
  · unfold N
    rw [mul_add, mul_div_cancel₀ _ hA.ne']
    linarith
  · have he := (le_div_iff₀ (by positivity : 0 < 2*N)).mp
      (show c ≤ 1/(2*N) from min_le_left _ _)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), show N*c*2 = c*(2*N) by ring]
    exact he
  · have he : c^2 ≤ A/(4*B*N*(1+N)) := by
      apply (Real.le_sqrt (by unfold c; positivity) (by positivity)).mp
      exact min_le_right _ _
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp he

theorem endpoint_lengths {m η q k d : ℝ}
    (hη : 0 < η) (_hη' : η ≤ 1) (hm : m ≤ 1-η)
    (hq : 0 ≤ q) (hd : 0 < d) (hd' : d ≤ η^2/4) (hdz : d ≤ 1-q-m)
    (hk : 0 < k) (hk' : k ≤ 1/2) (hkη : k ≤ η/2) :
    ∃ s l : ℝ, 0 < s ∧ s ≤ η/2 ∧ s^2 = d ∧
      0 < l ∧ m ≤ 1-q-l ∧ l = k*s^2/(q+s) := by
  let s := Real.sqrt d
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have hs' : s ≤ η/2 := (Real.sqrt_le_left (by positivity)).mpr (by linarith)
  have he : s^2 = d := Real.sq_sqrt hd.le
  let l := k*s^2/(q+s)
  obtain ⟨hp,hk1,_,_⟩ := deleted_weight (l := l) hs hq hk (by linarith) rfl
  refine ⟨s,l,hs,hs',he,hp,?_,rfl⟩
  rcases le_total q (η/2) with h | h
  · have hu := hk1.trans (mul_le_of_le_one_left hs.le (show k ≤ 1 by linarith))
    linarith
  · have hn : l ≤ d := by
      apply (div_le_iff₀ (by positivity : 0 < q+s)).mpr
      rw [he, mul_comm k]
      exact mul_le_mul_of_nonneg_left (by linarith) hd.le
    linarith

theorem switch_lengths {m η q N c δ : ℝ} (hB : 0 < B)
    (hη' : η ≤ 1/2) (hm : m ≤ 1-η)
    (hq : 0 < q) (hs : q < η/2) (hd : 0 < δ)
    (hN : 1 ≤ N) (hc : 0 < c) (hcN : N*c ≤ 1/2)
    (hcA : 4*B*N*(1+N)*c^2 ≤ A) :
    ∃ l : ℝ, 0 < l ∧ l < q ∧ N*l ≤ q ∧ 1/2 ≤ 1-q-N*l ∧ m ≤ 1-q-N*l ∧
      4*B*q*N*(1+N)*l^2 ≤ A*δ ∧ l^2 = c^2 * min (q^2) (δ/q) := by
  let w := min (q^2) (δ/q)
  have hp : 0 < w := by unfold w; positivity
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hq' : Real.sqrt w ≤ q := (Real.sqrt_le_left hq.le).mpr (min_le_left _ _)
  let l := c*Real.sqrt w
  have hl : 0 < l := by unfold l; positivity
  have hnl : N*l ≤ q/2 := by
    unfold l
    rw [← mul_assoc]
    exact (mul_le_mul hcN hq' (Real.sqrt_nonneg _) (by norm_num)).trans (by linarith)
  have he : l^2 = c^2*w := by
    unfold l
    rw [mul_pow, Real.sq_sqrt hp.le]
  have hlq := (le_mul_of_one_le_left hl.le hN).trans hnl
  refine ⟨l,hl,by linarith,by linarith,by linarith,by linarith,?_,he⟩
  have hw : q*w ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hq).mp (min_le_right _ _)
  calc
    _ = (4*B*N*(1+N)*c^2)*(q*w) := by rw [he]; ring
    _ ≤ A*δ := mul_le_mul hcA hw (by positivity)
      (le_trans (by positivity) hcA)

/-- Quantitative continuity of the potential with respect to the source. -/
theorem potential_difference {S' : ℝ → ℝ}
    (h : Integrable S μ) (h' : Integrable S' μ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |pot S t - pot S' t| ≤ ∫ u, |S u - S' u| ∂μ := by
  unfold pot
  rw [← integral_sub (pot_integrable h ht) (pot_integrable h' ht),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae ((pot_integrable h ht).sub' (pot_integrable h' ht)).norm
      (h.sub' h').abs ?_)
  have hunit : ∀ᵐ u ∂μ, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hunit] with u hu
  have hl : 0 ≤ min t u - t*u := sub_nonneg.mpr (le_min
    (mul_le_of_le_one_right ht.1 hu.2) (mul_le_of_le_one_left hu.1.le ht.2))
  have hu' : min t u - t*u ≤ 1 := (sub_le_self _ (mul_nonneg ht.1 hu.1.le)).trans
    ((min_le_left t u).trans ht.2)
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hl]
  exact mul_le_of_le_one_left (abs_nonneg _) hu'

private theorem mass_abs {a b : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |mass S a b| ≤ B * |b-a| := by
  rw [mass, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro t ht
  have ht' := uIcc_subset_Icc ha hb (Ioc_subset_Icc_self ht)
  have h := pot_bounds hA hS.integrable hS.lo hS.hi ht'
  rw [Real.norm_eq_abs, abs_of_nonneg ((mul_nonneg (mul_nonneg hA.le ht'.1)
    (sub_nonneg.mpr ht'.2)).trans h.1)]
  exact h.2.trans ((mul_le_of_le_one_right (mul_nonneg hB ht'.1)
    (sub_le_self _ ht'.1)).trans (mul_le_of_le_one_right hB ht'.2))

private theorem mass_move {a b : ℝ} {S' : ℝ → ℝ} {C : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S) (hS' : Band A B S')
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hlip : (∫ u, |S u - S' u| ∂μ) ≤ C) :
    |mass S 0 a - mass S' 0 b| ≤ C + B*|a-b| := by
  refine (abs_sub_le _ (mass S' 0 a) _).trans (add_le_add ?_ ?_)
  · rw [mass, mass, ← intervalIntegral.integral_sub
      (integral_pot hA hB hS le_rfl ha.1 ha.2) (integral_pot hA hB hS' le_rfl ha.1 ha.2),
      ← Real.norm_eq_abs]
    have hh : C*|a-0| ≤ C := by
      rw [sub_zero,abs_of_nonneg ha.1]
      exact mul_le_of_le_one_right hC ha.2
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const ?_) hh
    intro t ht
    have ht' := uIcc_subset_Icc (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
      ha (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs]
    exact (potential_difference hS.integrable hS'.integrable ht').trans hlip
  · rw [mass, mass, intervalIntegral.integral_interval_sub_left
      (integral_pot hA hB hS' le_rfl ha.1 ha.2) (integral_pot hA hB hS' le_rfl hb.1 hb.2)]
    exact mass_abs hA hB hS' hb ha

private theorem continuous_primitive {X C D : ℝ} (T : ℝ → ℝ → ℝ) (z : ℝ → ℝ)
    (hA : 0 < A) (hB : 0 < B) (hT : ∀ x ∈ Icc (0:ℝ) X, Band A B (T x))
    (hC : 0 ≤ C) (hlip : ∀ x ∈ Icc (0:ℝ) X, ∀ y ∈ Icc (0:ℝ) X,
      (∫ t, |T x t - T y t| ∂μ) ≤ C * |x-y|)
    (hz : ∀ x ∈ Icc (0:ℝ) X, z x ∈ Icc (0:ℝ) 1) (hD : 0 ≤ D)
    (hmove : ∀ x y : ℝ, |z x - z y| ≤ D * |x-y|) :
    ContinuousOn (fun x => mass (T x) 0 (z x)) (Icc (0:ℝ) X) := by
  have H : LipschitzOnWith ⟨C+B*D, by positivity⟩
      (fun x => mass (T x) 0 (z x)) (Icc (0:ℝ) X) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    refine (mass_move hA hB.le (hT x hx) (hT y hy) (hz x hx) (hz y hy)
      (mul_nonneg hC (abs_nonneg _)) (hlip x hx y hy)).trans ?_
    change _ ≤ (C+B*D)*|x-y|
    rw [add_mul, mul_assoc B]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmove x y) hB.le)
  exact H.continuousOn

private theorem mass_split {a b : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    mass S a b = mass S 0 b - mass S 0 a :=
  (intervalIntegral.integral_interval_sub_left
    (integral_pot hA hB hS le_rfl hb.1 hb.2) (integral_pot hA hB hS le_rfl ha.1 ha.2)).symm

private theorem continuous_fixed {X C a : ℝ} (T : ℝ → ℝ → ℝ)
    (hA : 0 < A) (hB : 0 < B) (hT : ∀ x ∈ Icc (0:ℝ) X, Band A B (T x))
    (hC : 0 ≤ C) (hlip : ∀ x ∈ Icc (0:ℝ) X, ∀ y ∈ Icc (0:ℝ) X,
      (∫ t, |T x t - T y t| ∂μ) ≤ C * |x-y|)
    (ha : a ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun x => mass (T x) 0 a) (Icc (0:ℝ) X) :=
  continuous_primitive T (fun _ => a) hA hB hT hC hlip (fun _ _ => ha)
    (D := 0) le_rfl (by intros; simp)

theorem endpoint_continuous {s l q C : ℝ} (T : ℝ → ℝ → ℝ)
    (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) (hs' : s ≤ 1) (hq : 0 ≤ q)
    (hl : 0 ≤ l) (hfit : 0 ≤ 1-q-l)
    (hT : ∀ x ∈ Icc (0:ℝ) 1, Band A B (T x))
    (hC : 0 ≤ C) (hlip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      (∫ t, |T x t - T y t| ∂μ) ≤ C * |x-y|) :
    ContinuousOn (fun x => mass (T x) 0 (x*s) - mass (T x) (1-q-l) (1-q))
      (Icc (0:ℝ) 1) := by
  have ha : 1-q ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hb : 1-q-l ∈ Icc (0:ℝ) 1 := ⟨hfit,by linarith⟩
  have h1 := continuous_primitive T (fun x => x*s) hA hB hT hC hlip
    (by
      intro x hx
      exact ⟨mul_nonneg hx.1 hs.le,(mul_le_of_le_one_left hs.le hx.2).trans hs'⟩)
    hs.le (by
      intro x y
      rw [← sub_mul,abs_mul,abs_of_pos hs,mul_comm])
  have h2 := continuous_fixed T hA hB hT hC hlip ha
  have h3 := continuous_fixed T hA hB hT hC hlip hb
  refine (h1.sub (h2.sub h3)).congr ?_
  intro x hx
  dsimp only
  rw [mass_split hA hB.le (hT x hx) hb ha]

theorem switch_continuous {q l N C : ℝ} (T : ℝ → ℝ → ℝ)
    (hA : 0 < A) (hB : 0 < B) (hl : 0 < l) (hlq : l ≤ q)
    (hN : 1 ≤ N) (hfit : 0 ≤ 1-q-N*l)
    (hT : ∀ x ∈ Icc (0:ℝ) N, Band A B (T x))
    (hC : 0 ≤ C) (hlip : ∀ x ∈ Icc (0:ℝ) N, ∀ y ∈ Icc (0:ℝ) N,
      (∫ t, |T x t - T y t| ∂μ) ≤ C * |x-y|) :
    ContinuousOn (fun x => mass (T x) (1-q) (1-q+l) -
      mass (T x) (1-q-x*l) (1-q)) (Icc (0:ℝ) N) := by
  have hn := mul_nonneg (zero_le_one.trans hN) hl.le
  have ha : 1-q ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hb : 1-q+l ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hz (x : ℝ) (hx : x ∈ Icc (0:ℝ) N) : 1-q-x*l ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [mul_le_mul_of_nonneg_right hx.2 hl.le],
      by linarith [mul_nonneg hx.1 hl.le]⟩
  have h1 := continuous_primitive T (fun x => 1-q-x*l) hA hB hT hC hlip hz
    hl.le (by
      intro x y
      rw [show 1-q-x*l-(1-q-y*l) = (y-x)*l by ring,abs_mul,abs_of_pos hl,
        abs_sub_comm y x,mul_comm])
  have h2 := continuous_fixed T hA hB hT hC hlip ha
  have h3 := continuous_fixed T hA hB hT hC hlip hb
  refine ((h3.sub h2).sub (h2.sub h1)).congr ?_
  intro x hx
  dsimp only
  rw [mass_split hA hB.le (hT x hx) ha hb, mass_split hA hB.le (hT x hx) (hz x hx) ha]

end Roots
