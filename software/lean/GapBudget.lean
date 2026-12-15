import Roots

/-!
# Two gap-preserving perturbations at positive variance tolerance

The width equations make the signed gap integral vanish exactly. The
potential is that of the sum of the actual slopes. Both estimates are
two-sided, with the sign referring to the oriented variance.
-/

noncomputable section
open Set MeasureTheory Gram Canc
namespace Roots
variable {A B : ℝ} {S : ℝ → ℝ}

/-- Choose the length in the separated regime. The parameter c is
the square of a length factor. -/
theorem far_lengths {e c η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (he : 0 < e)
    (he' : e ≤ η^2/4) (hc : 0 < c) (hc' : c ≤ 1) (hsm : 2*B*c ≤ A) :
    ∃ l : ℝ, 0 < l ∧ l ≤ η/2 ∧ c*e ≤ l^2 ∧ B*l^2 ≤ A*e := by
  refine ⟨Real.sqrt (c*e), by positivity, ?_, ?_⟩
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, (mul_le_of_le_one_left he.le hc').trans (by linarith)⟩
  rw [Real.sq_sqrt (by positivity)]
  refine ⟨le_rfl, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hsm he.le, mul_nonneg hB (mul_nonneg hc.le he.le)]

theorem near_lengths {q e c : ℝ} (hB : 0 ≤ B) (he : 0 < e)
    (hc : 0 < c) (hc' : c ≤ 1) (hq : 0 < q) (hsm : 2*B*c ≤ A) :
    ∃ l : ℝ, 0 < l ∧ l ≤ q ∧ c*min (q^2) (e/q) ≤ l^2 ∧ 2*B*q*l^2 ≤ A*e := by
  let T := min (q^2) (e/q)
  have hT : 0 < T := by unfold T; positivity
  have hqT : T*q ≤ e := (le_div_iff₀ hq).mp (min_le_right _ _)
  refine ⟨Real.sqrt (c*T), by positivity, ?_, ?_⟩
  · exact (Real.sqrt_le_iff).mpr ⟨hq.le,
      (mul_le_of_le_one_left hT.le hc').trans (min_le_left _ _)⟩
  rw [Real.sq_sqrt (by positivity)]
  exact ⟨le_rfl, by linarith only [mul_le_mul_of_nonneg_right hsm he.le,
    mul_le_mul_of_nonneg_left hqT (mul_nonneg hB hc.le)]⟩

theorem far_width {q l : ℝ} (hl : 0 ≤ l) (hlq : l ≤ q) :
    let d := q - Real.sqrt (q^2-l^2)
    0 ≤ d ∧ d ≤ q ∧ q*d-d^2/2 = l^2/2 := by
  have hs := Real.sq_sqrt (show 0 ≤ q^2-l^2 by nlinarith)
  have hn := Real.sqrt_nonneg (q^2-l^2)
  exact ⟨by nlinarith, sub_le_self _ hn, by linarith only [hs]⟩

theorem near_width {q l : ℝ} (hl : 0 ≤ l) (hlq : l ≤ q) :
    let d := Real.sqrt (q^2+2*q*l-l^2)-q
    0 ≤ d ∧ d ≤ l ∧ q*d+d^2/2 = q*l-l^2/2 := by
  have hs := Real.sq_sqrt (show 0 ≤ q^2+2*q*l-l^2 by nlinarith)
  have hn := Real.sqrt_nonneg (q^2+2*q*l-l^2)
  exact ⟨by nlinarith, by nlinarith, by linarith only [hs]⟩

theorem far_budget {q l : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (hl : 0 ≤ l) (hle : l ≤ 1/2) (hlq : l ≤ q) (hq : q ≤ 1) :
    let d := q - Real.sqrt (q^2-l^2)
    0 ≤ d ∧ d ≤ q ∧ q*d-d^2/2 = l^2/2 ∧
    0 ≤ mass S 0 l + mass S (1-q) (1-q+d) ∧
    mass S 0 l + mass S (1-q) (1-q+d) ≤ B*l^2 := by
  intro d
  obtain ⟨hd, hdq, heq⟩ := far_width hl hlq
  change 0 ≤ d at hd
  change d ≤ q at hdq
  change q*d-d^2/2 = l^2/2 at heq
  have h0 := gain_bounds hA hB hS hl hle
  have hr := loss_bounds (q := q-d) (l := d) (η := 0) hA hB hS
    (sub_nonneg.mpr hdq) hd le_rfl (by linarith)
  rw [show 1-(q-d)-d = 1-q by ring, show 1-(q-d) = 1-q+d by ring] at hr
  refine ⟨hd, hdq, heq, ?_, ?_⟩
  · linarith only [h0.1, hr.1, mul_nonneg hA.le (sq_nonneg l)]
  · linarith only [h0.2, hr.2, congrArg (fun t : ℝ => B*t) heq]

theorem near_budget {q l : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hS : Band A B S)
    (hl : 0 ≤ l) (hlq : l ≤ q) (hq : 0 < q) (hfit : l ≤ 1-q) :
    let d := Real.sqrt (q^2+2*q*l-l^2)-q
    0 ≤ d ∧ d ≤ l ∧ q*d+d^2/2 = q*l-l^2/2 ∧
    0 ≤ mass S (1-q) (1-q+l) - mass S (1-q-d) (1-q) ∧
    mass S (1-q) (1-q+l) - mass S (1-q-d) (1-q) ≤ 2*B*q*l^2 := by
  intro d
  obtain ⟨hd, hdl, heq⟩ := near_width hl hlq
  change 0 ≤ d at hd
  change d ≤ l at hdl
  change q*d+d^2/2 = q*l-l^2/2 at heq
  have hs := left_adjusted hA hB hS hq hd (by linarith)
  rw [heq] at hs
  rcases hl.eq_or_lt with h | h
  · have hz : d = 0 := le_antisymm (hdl.trans h.ge) hd
    refine ⟨hd,hdl,heq,?_⟩
    simp [mass, ← h, hz]

  have ht := right_adjusted hA hB hS (by linarith : q ≤ 1) h hlq
  have hmass : 0 ≤ q*l-l^2/2 := by nlinarith
  have hsmall := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hdl hB) hmass
  exact ⟨hd,hdl,heq,sub_nonneg.mpr (hs.2.trans ht.1),
    by linarith only [hs.1,ht.2,hsmall,mul_nonneg hB (pow_nonneg hl 3)]⟩
end Roots
