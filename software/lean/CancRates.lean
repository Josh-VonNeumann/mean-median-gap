import CancUpper

/-!
# Uniform rates at a prescribed switching rank

The constant depends only on the ratio of the slope bounds and the
lower bound on the split rank. The endpoint convention omits the
separation term when the switch reaches rank one.
-/

noncomputable section
open MeasureTheory Set Gram
namespace Canc

/-- The square of the joint tolerance scale. -/
def scaleSq (m τ δ e : ℝ) : ℝ :=
  let D := min ((Real.sqrt δ + (1-τ))^2) (τ-m+e)
  if τ < 1 then min D ((δ+e)/(1-τ)) else D

private theorem edge_rates {R η q z δ e : ℝ}
    (hr : 1 ≤ R) (hη : 0 < η) (hη1 : η ≤ 1)
    (hq : 0 ≤ q) (hz : 0 ≤ z) (hd : 0 ≤ δ) (he : 0 ≤ e) :
    let J := min (δ + q^2) (R*z + 2*e)
    let D := min ((Real.sqrt δ + q)^2) (z+e)
    J ≤ 20*R^2/η*D ∧ 2*J ≤ 20*R^2/η*D := by
  intro J D
  have hR := zero_lt_one.trans_le hr
  have hC : 4*R ≤ 20*R^2/η :=
    le_trans (by nlinarith only [hr, mul_le_mul_of_nonneg_left hr hR.le])
      (le_div_self (by positivity) hη hη1)
  have hj : 0 ≤ J := le_min (by positivity) (by positivity)
  have h : 2*J ≤ 20*R^2/η*D := by
    unfold D
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 20*R^2/η)]
    apply le_min
    · have hx : δ + q^2 ≤ (Real.sqrt δ + q)^2 := by
        linarith only [Real.sq_sqrt hd, mul_nonneg (Real.sqrt_nonneg δ) hq]
      have h₂ : 2 ≤ 20*R^2/η := by linarith only [hr, hC]
      exact mul_le_mul h₂ ((min_le_left _ _).trans hx) hj (by positivity)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (add_nonneg hz he))
      have hu : J ≤ R*z + 2*e := min_le_right _ _
      linarith only [hu, mul_le_mul_of_nonneg_right hr he, mul_nonneg hR.le hz]
  exact ⟨by linarith only [hj,h], h⟩

private theorem separation_rates {A B η m q δ e : ℝ}
    (ha : 0 < A) (hab : A ≤ B) (hη : 0 < η) (hηm : η ≤ m) (hm1 : m ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 ≤ δ) (he : 0 ≤ e) :
    let W := (δ + e/m) / (A/B*q/2)
    let T := (δ+e)/q
    let C := 20*(B/A)^2/η
    W ≤ C*T ∧ (2 + 2*B/A)*W + 2*e ≤ C*T := by
  intro W T C
  have hb := ha.trans_le hab
  have hm := hη.trans_le hηm
  have hη1 := hηm.trans hm1
  have hr : 1 ≤ B/A := (one_le_div ha).mpr hab
  have hT : 0 ≤ T := by unfold T; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have het : e ≤ T :=
    (le_add_of_nonneg_left hd).trans (le_div_self (add_nonneg hd he) hq hq1)
  have hstep : δ + e/m ≤ (δ+e)/η := by
    rw [add_div]
    exact add_le_add (le_div_self hd hη hη1) (div_le_div_of_nonneg_left he hη hηm)
  have hw : W ≤ 2*(B/A)/η*T := by
    refine le_trans (div_le_div_of_nonneg_right hstep (by positivity : 0 ≤ A/B*q/2)) ?_
    unfold T
    apply le_of_eq
    field_simp
    ring
  have hu : (2 + 2*B/A)*W ≤ 8*(B/A)^2/η*T := by
    calc
      _ ≤ (4*(B/A)) * (2*(B/A)/η*T) := by
        rw [mul_div_assoc 2 B A]
        exact mul_le_mul (by linarith only [hr]) hw hW (by positivity)
      _ = _ := by ring
  have hf : 1 ≤ (B/A)^2/η :=
    le_trans (one_le_pow₀ hr) (le_div_self (sq_nonneg _) hη hη1)
  have hcost : e ≤ (B/A)^2/η*T := het.trans (le_mul_of_one_le_left hT hf)
  have final : (2 + 2*B/A)*W + 2*e ≤ C*T := by
    unfold C
    rw [mul_div_assoc 8 _ _] at hu
    rw [mul_div_assoc 20 _ _]
    linarith only [hu, hcost, he]
  refine ⟨le_trans ?_ final, final⟩
  have hfac : 1 ≤ 2 + 2*B/A := by rw [mul_div_assoc]; linarith only [hr]
  exact (le_mul_of_one_le_left hW hfac).trans (le_add_of_nonneg_right (by positivity))

/-- Joint upper rates for the normalized slope mass and for the
first and second moments of the centered quantile difference. -/
theorem joint_rates {g h : ℝ → ℝ} {A B m τ e δ η : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |g t - h t| ≤ 1)
    (he : 0 ≤ e) (hv : |energy g - energy h| ≤ A * e) (hd : deficit m g h ≤ δ)
    (hd0 : 0 ≤ δ) (hη : 0 < η) (hηm : η ≤ m) (hm1 : m ≤ 1) :
    let C := 20*(B/A)^2/η
    let L₂ := scaleSq m τ δ e
    (∫ t, |g t - h t| ∂μ)^2 ≤ 16*C*L₂ ∧
    (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤ C*L₂ ∧
    (∫ x, (changeQ g x - changeQ h x)^2 ∂μ)^2 ≤ 16*C^3*L₂^3 := by
  intro C L₂
  have hp := joint_upper hg hh hA hab lo hi hm hmτ ht hsign hlimit he hv hd
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨h0,h1⟩ := edge_rates ((one_le_div hA).mpr hab) hη (hηm.trans hm1)
    (sub_nonneg.mpr ht) (sub_nonneg.mpr hmτ) hd0 he
  have both : (∫ t, |g t - h t| ∂μ)^2 ≤ 16*(C*L₂) ∧
      (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤ C*L₂ := by
    obtain ⟨hx,hy,_⟩ := hp
    refine ⟨hx.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)), hy.trans ?_⟩ <;>
      unfold L₂ scaleSq <;> dsimp only
    · split_ifs with hτ
      · obtain ⟨hs,_⟩ := separation_rates hA hab hη hηm hm1 (sub_pos.mpr hτ)
          (sub_le_self 1 (hm.le.trans hmτ)) hd0 he
        rw [mul_min_of_nonneg _ _ hC]
        exact min_le_min h0 hs
      · exact h0
    · split_ifs with hτ
      · obtain ⟨_,hs⟩ := separation_rates hA hab hη hηm hm1 (sub_pos.mpr hτ)
          (sub_le_self 1 (hm.le.trans hmτ)) hd0 he
        rw [mul_min_of_nonneg _ _ hC]
        exact min_le_min h1 hs
      · exact h1
  refine ⟨by rw [mul_assoc]; exact both.1, both.2, ?_⟩
  have hl1 := both.2
  simp_rw [← changeQ_sub hg hh] at hl1 ⊢
  refine (changeQ_fourth (hg.sub' hh) both.1 hl1).trans ?_
  exact le_of_eq (by ring)

end Canc
