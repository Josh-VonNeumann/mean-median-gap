import TailCriterion
import CancRates

/-!
# Joint upper estimates when the lower slope may vanish

The two new inputs are lower bounds on the integrated moment and the
tail mass of the slope sum. This file assembles the upper estimates at
all switches, including the peak. The branch interpretation, conversion
to transport distance and lower constructions use the manuscript.
-/

noncomputable section
open MeasureTheory Set Gram

namespace Canc

-- The private endpoint and scalar estimates follow CancRange and CancRates.
-- The integral estimate here uses a weighted moment in place of a positive slope.
private theorem tail_range_point {A B m τ t v x : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hv : A*t*(1-t) ≤ v ∧ v ≤ B*t*(1-t))
    (hs : (t < m ∨ τ < t → 0 ≤ x) ∧ (m ≤ t → t ≤ τ → x ≤ 0))
    (hx : |x| ≤ 1) :
    A/2 * (min t (1-t) * |x|) ≤ v*x + (Icc m τ).indicator (fun _ => B/2) t := by
  have hmin : min t (1-t) / 2 ≤ t*(1-t) := by
    rcases le_total t (1-t) with h | h
    · rw [min_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_left h ht.1]
    · rw [min_eq_right h]
      nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.2)]
  have hl : A/2 * min t (1-t) ≤ v := by
    linarith only [hv.1, mul_le_mul_of_nonneg_left hmin hA.le]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hl (abs_nonneg x)).trans ?_
  by_cases hin : t ∈ Icc m τ
  · rw [indicator_of_mem hin]
    have hu : v ≤ B/4 := by
      have h : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
      linarith only [hv.2, mul_le_mul_of_nonneg_left h hB]
    have he := mul_le_mul hu hx (abs_nonneg x) (by positivity)
    rw [abs_of_nonpos (hs.2 hin.1 hin.2)] at he ⊢
    linarith only [he]
  · have h : t < m ∨ τ < t := by
      by_contra! hn
      exact hin hn
    rw [indicator, if_neg hin, add_zero, abs_of_nonneg (hs.1 h)]

/-- Control of the distance-to-endpoint weight, including a switch at
rank one and a switch coinciding with the median. -/
theorem tail_range_edge {S f : ℝ → ℝ} {A B m τ e : ℝ}
    (hf : Integrable f μ) (hS : Integrable S μ) (hA : 0 < A) (hab : A ≤ B)
    (hmom : A ≤ kernelMoment S)
    (lo : ∀ᵐ s ∂μ, 0 ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ f t) ∧ (m ≤ t → t ≤ τ → f t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |f t| ≤ 1) (hv : |∫ t, pot S t * f t ∂μ| ≤ A * e) :
    (∫ t, min t (1-t) * |f t| ∂μ) ≤ B/A * (τ-m) + 2*e := by
  have hB := hA.le.trans hab
  have ranks : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le, h.2⟩
  have iw := edge_integrable hf
  have ip := test_integrable hf hB (pot_zero S)
    (fun _ hx _ hy => zero_pot_lip hS lo hi hB hx hy)
  have ii : Integrable ((Icc m τ).indicator (fun _ => B/2)) μ :=
    (integrable_const _).indicator measurableSet_Icc
  have hlen : (∫ t, (Icc m τ).indicator (fun _ => B/2) t ∂μ) = (τ-m)*(B/2) := by
    have sub : Icc m τ ⊆ Ioc (0 : ℝ) 1 :=
      fun _ h => ⟨hm.trans_le h.1, h.2.trans ht⟩
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, measureReal_def,
      Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left sub,
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hmτ)]
  apply le_of_mul_le_mul_left _ (show 0 < A/2 by positivity)
  calc
    _ ≤ (∫ t, pot S t * f t ∂μ) + ∫ t, (Icc m τ).indicator (fun _ => B/2) t ∂μ := by
      rw [← integral_const_mul, ← integral_add ip ii]
      refine integral_mono_ae (iw.const_mul _) (ip.add ii) ?_
      filter_upwards [ranks, hsign, hlimit] with t h hs hx
      have hup : pot S t ≤ B*t*(1-t) := by
        rw [← pot_const B h]
        unfold pot
        refine integral_mono_ae (pot_integrable hS h)
          (pot_integrable (integrable_const _) h) ?_
        filter_upwards [ranks,hi] with s hst hh
        exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (le_min
          (mul_le_of_le_one_right h.1 hst.2) (mul_le_of_le_one_left hst.1 h.2)))
      exact tail_range_point hA hB h ⟨moment_pot_lower hS lo hmom h,hup⟩ hs hx
    _ ≤ A*e + (τ-m)*(B/2) := by
      rw [hlen]
      exact add_le_add_right ((le_abs_self _).trans hv) _
    _ = _ := by
      field_simp
      ring

private theorem tail_edge_rates {R η q z δ e : ℝ}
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

private theorem tail_separation_rates {A B η m q δ e : ℝ}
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

/-- The joint upper rates of Theorem 5.1 for both oriented branches.
Here A is the effective lower bound in normalized units. The tail
assumption imposes no constraint at the peak. -/
theorem tail_joint_rates {g h : ℝ → ℝ} {A B β m τ e δ η : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (lo : ∀ᵐ s ∂μ, 0 ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hβ : 0 < β) (hβB : β ≤ B/2) (hA : 0 < A) (ha : A ≤ β^2/(8*B))
    (hmom : A ≤ kernelMoment (fun s => g s + h s))
    (hfloor : β*(1-τ)^2 ≤ tailMass (fun s => g s + h s) τ)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |g t - h t| ≤ 1)
    (he : 0 ≤ e) (hv : |energy g - energy h| ≤ A * e) (hd : deficit m g h ≤ δ)
    (hd0 : 0 ≤ δ) (hη : 0 < η) (hηm : η ≤ m) :
    let C := 20*(B/A)^2/η
    let L₂ := scaleSq m τ δ e
    (∫ t, |g t - h t| ∂μ)^2 ≤ 16*C*L₂ ∧
    (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤ C*L₂ ∧
    (∫ x, (changeQ g x - changeQ h x)^2 ∂μ)^2 ≤ 16*C^3*L₂^3 := by
  intro C L₂
  have hB : 0 < B := by linarith
  have hab : A ≤ B := by
    refine ha.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    nlinarith [sq_nonneg (B-β),mul_le_mul_of_nonneg_left hβB hβ.le]
  have hm1 := hmτ.trans ht
  have hf := hg.sub' hh
  have hv' : |∫ t, pot (fun s => g s + h s) t * (g t - h t) ∂μ| ≤ A * e := by
    rw [variance_identity hg hh]
    exact hv
  have hed := le_min (edge_gap hf hm hmτ ht hsign hlimit hd)
    (tail_range_edge hf (hg.add'' hh) hA hab hmom lo hi hm hmτ ht hsign hlimit hv')
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨h0,h1⟩ := tail_edge_rates ((one_le_div hA).mpr hab) hη (hηm.trans hm1)
    (sub_nonneg.mpr ht) (sub_nonneg.mpr hmτ) hd0 he
  have he0 := (error_le_edge hf τ).trans (hed.trans h0)
  have hl0 := (edge_l1 hf).trans
    ((mul_le_mul_of_nonneg_left hed (by norm_num : (0:ℝ) ≤ 2)).trans h1)
  simp_rw [changeQ_sub hg hh] at hl0
  have both : error τ (fun t => g t - h t) ≤ C*L₂ ∧
      (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤ C*L₂ := by
    unfold L₂ scaleSq
    dsimp only
    split_ifs with hτ
    · obtain ⟨hs,hu⟩ := tail_separation_rates hA hab hη hηm hm1 (sub_pos.mpr hτ)
        (sub_le_self 1 (hm.le.trans hmτ)) hd0 he
      obtain ⟨herr,hl⟩ := tail_switch_bound hg hh lo hi hβ hβB hA ha hmom hfloor
        hm hmτ hτ hsign he hv hd
      rw [mul_min_of_nonneg _ _ hC]
      exact ⟨le_min he0 (herr.trans hs),le_min hl0 (hl.trans hu)⟩
    · exact ⟨he0,hl0⟩
  have hm' := (mass_bound16 hf hlimit).trans
    (mul_le_mul_of_nonneg_left both.1 (by norm_num : (0:ℝ) ≤ 16))
  refine ⟨by rw [mul_assoc]; exact hm', both.2, ?_⟩
  have hl1 := both.2
  simp_rw [← changeQ_sub hg hh] at hl1 ⊢
  refine (changeQ_fourth hf hm' hl1).trans ?_
  exact le_of_eq (by ring)

end Canc
