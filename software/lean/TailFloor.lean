import TailRates

/-!
# Effective constant from the active interval, Section 5

In the oriented coordinates of Section 3.1, G is the reference slope
and S is the sum of the reference and comparison slopes. On the lower
branch G has a positive floor between m and τ. On the reflected upper
branch it has a positive floor to the left of m.
-/

noncomputable section
open MeasureTheory Set Gram
namespace Canc

variable {G S : ℝ → ℝ} {τ η m h₀ β B : ℝ}

def effectiveFloor (η h₀ β B : ℝ) : ℝ :=
  min (η^3 * min h₀ β / 4) (β^2/(8*B))

private theorem unit_support : ∀ᵐ s ∂μ, s ∈ Ioc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

private theorem imom (hG : Integrable G μ) :
    Integrable (fun s => s * (1-s) * G s) μ := by
  refine hG.bdd_mul' (c := 1)
    (continuous_id.mul (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  filter_upwards [unit_support] with s hs
  have hw := sub_nonneg.mpr hs.2
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hs.1.le hw)]
  exact (mul_le_of_le_one_left hw hs.2).trans (sub_le_self _ hs.1.le)

private theorem moment_tail (hG : Integrable G μ) (hn : ∀ᵐ s ∂μ, 0 ≤ G s)
    (τ : ℝ) : τ * tailMass G τ ≤ kernelMoment G := by
  have it : Integrable (fun s => (1-s)*(Ioi τ).indicator G s) μ := by
    refine (hG.indicator measurableSet_Ioi).bdd_mul' (c := 1)
      (continuous_const.sub continuous_id).aestronglyMeasurable ?_
    filter_upwards [unit_support] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact sub_le_self _ hs.1.le
  rw [tailMass, ← integral_const_mul]
  refine integral_mono_ae (it.const_mul _) (imom hG) ?_
  filter_upwards [unit_support, hn] with s hs he
  have hw := mul_nonneg (sub_nonneg.mpr hs.2) he
  rw [mul_assoc s]
  by_cases h : s ∈ Ioi τ
  · rw [indicator_of_mem h]
    exact mul_le_mul_of_nonneg_right (le_of_lt h) hw
  · simp only [indicator,h,if_false,mul_zero]
    exact mul_nonneg hs.1.le hw

private theorem moment_window {a b w : ℝ} (hG : Integrable G μ) (hn : ∀ᵐ s ∂μ, 0 ≤ G s)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hw : ∀ᵐ s ∂μ, s ∈ Ioo a b → w ≤ s*(1-s)*G s) :
    (b-a)*w ≤ kernelMoment G := by
  have ii : Integrable ((Ioo a b).indicator (fun _ => w)) μ :=
    (integrable_const _).indicator measurableSet_Ioo
  have hs : Ioo a b ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨ha.trans_lt h.1,h.2.le.trans hb⟩
  calc
    _ = ∫ s, (Ioo a b).indicator (fun _ => w) s ∂μ := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
        measureReal_def, Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left hs, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    _ ≤ _ := by
      refine integral_mono_ae ii (imom hG) ?_
      filter_upwards [unit_support, hn, hw] with s h he hh
      rw [indicator]
      split
      · exact hh (by assumption)
      · exact mul_nonneg (mul_nonneg h.1.le (sub_nonneg.mpr h.2)) he

/-- The lower bound for the moment supplied by either active interval
or by the tail, uniformly in the switch and including the peak. -/
theorem effective_moment (hG : Integrable G μ) (hn : ∀ᵐ s ∂μ, 0 ≤ G s)
    (hη : 0 < η) (hηm : η ≤ m) (hm1 : m ≤ 1-η) (hmτ : m ≤ τ)
    (hh : 0 < h₀) (hb : 0 < β)
    (shape : (∀ᵐ s ∂μ, m < s → s < τ → h₀ ≤ G s) ∨
             (∀ᵐ s ∂μ, s < m → h₀ ≤ G s))
    (hfloor : β*(1-τ)^2 ≤ tailMass G τ) (B : ℝ) :
    effectiveFloor η h₀ β B ≤ kernelMoment G := by
  refine (min_le_left _ _).trans ?_
  rcases le_or_gt (η/2) (1-τ) with hq|hq
  · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ η/2) hq 2
    calc
      _ ≤ η^3*β/4 := by gcongr; exact min_le_right _ _
      _ = η*(β*(η/2)^2) := by ring
      _ ≤ τ*tailMass G τ := mul_le_mul (hηm.trans hmτ)
        ((mul_le_mul_of_nonneg_left hsq hb.le).trans hfloor) (by positivity)
        (hη.le.trans (hηm.trans hmτ))
      _ ≤ _ := moment_tail hG hn τ
  have hlow : η^3 * min h₀ β / 4 ≤ (η/2)*(η*(η/2)*h₀) := by
    calc
      _ ≤ η^3*h₀/4 := by gcongr; exact min_le_left _ _
      _ = _ := by ring
  refine hlow.trans ?_
  rcases shape with lower|upper
  · rw [show η/2*(η*(η/2)*h₀) = (m+η/2-m)*(η*(η/2)*h₀) by ring]
    refine moment_window hG hn (hη.le.trans hηm) (by linarith) (by linarith) ?_
    filter_upwards [lower] with s hs hin
    have h₁ := hηm.trans hin.1.le
    have h₂ : η/2 ≤ 1-s := by linarith [hin.2]
    exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (hη.le.trans h₁))
      (hs hin.1 (by linarith [hin.2])) hh.le
      (mul_nonneg (hη.le.trans h₁) (le_trans (by positivity) h₂))
  · rw [show η/2*(η*(η/2)*h₀) = (η-η/2)*(η*(η/2)*h₀) by ring]
    refine moment_window hG hn (by positivity) (by linarith) (by linarith) ?_
    filter_upwards [upper] with s hs hin
    have h₁ := hin.1.le
    have h₂ : η ≤ 1-s := by linarith [hin.2]
    rw [mul_comm η (η/2)]
    exact mul_le_mul (mul_le_mul h₁ h₂ hη.le (le_trans (by positivity) h₁))
      (hs (hin.2.trans_le hηm)) hh.le
      (mul_nonneg (le_trans (by positivity) h₁) (hη.le.trans h₂))

/-- The reflected upper branch satisfies the tail criterion with β=h₀/2. -/
theorem upper_tail_floor (hG : Integrable G μ) (ht : τ ∈ Icc (0:ℝ) 1)
    (hbound : ∀ᵐ s ∂μ, τ < s → h₀ ≤ G s) :
    h₀/2 * (1-τ)^2 ≤ tailMass G τ := by
  have hcont : Continuous (fun t : ℝ => (1-t)*h₀) :=
    (continuous_const.sub continuous_id).mul continuous_const
  have hint : Integrable (fun t : ℝ => (1-t)*h₀) μ := hcont.integrableOn_Ioc
  have it : Integrable (fun s => (1-s)*(Ioi τ).indicator G s) μ := by
    refine (hG.indicator measurableSet_Ioi).bdd_mul' (c := 1)
      (continuous_const.sub continuous_id).aestronglyMeasurable ?_
    filter_upwards [unit_support] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact sub_le_self _ hs.1.le
  calc
    _ = ∫ s, (Ioc τ 1).indicator (fun t => (1-t)*h₀) s ∂μ := by
      rw [integral_indicator measurableSet_Ioc, μ,
        Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left ht.1),
        ← intervalIntegral.integral_of_le ht.2]
      symm
      calc
        _ = ((1*h₀ - 1^2*(h₀/2)) - (τ*h₀ - τ^2*(h₀/2))) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => t*h₀-t^2*(h₀/2)) ?_ (hcont.intervalIntegrable τ 1)
          intro t _
          convert ((hasDerivAt_id' t).mul_const h₀).sub
            ((hasDerivAt_pow 2 t).mul_const (h₀/2)) using 1
          norm_num
          ring
        _ = _ := by ring
    _ ≤ _ := by
      refine integral_mono_ae (hint.indicator measurableSet_Ioc) it ?_
      filter_upwards [unit_support,hbound] with s hs hl
      simp only [indicator,mem_Ioc,mem_Ioi,hs.2,and_true]
      split
      · exact mul_le_mul_of_nonneg_left (hl (by assumption)) (sub_nonneg.mpr hs.2)
      · simp

/-- Normalized upper estimates with the reference G and the exact
effective constant in Theorem 5.1. G is one of g,h after orientation.
Domination by the sum suffices for this estimate. -/
theorem effective_rates {g h : ℝ → ℝ} {e δ : ℝ}
    (hG : Integrable G μ) (hn : ∀ᵐ s ∂μ, 0 ≤ G s)
    (hg : Integrable g μ) (hh : Integrable h μ)
    (href : ∀ᵐ s ∂μ, G s ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hη : 0 < η) (hηm : η ≤ m) (hm1 : m ≤ 1-η) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hmin : 0 < h₀) (hβ : 0 < β) (hβB : β ≤ B/2)
    (shape : (∀ᵐ s ∂μ, m < s → s < τ → h₀ ≤ G s) ∨
             (∀ᵐ s ∂μ, s < m → h₀ ≤ G s))
    (hfloor : β*(1-τ)^2 ≤ tailMass G τ)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |g t - h t| ≤ 1)
    (he : 0 ≤ e) (hv : |energy g - energy h| ≤ effectiveFloor η h₀ β B * e)
    (hd : deficit m g h ≤ δ) (hd0 : 0 ≤ δ) :
    let C := 20*(B / effectiveFloor η h₀ β B)^2/η
    let L₂ := scaleSq m τ δ e
    (∫ t, |g t - h t| ∂μ)^2 ≤ 16*C*L₂ ∧
    (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤ C*L₂ ∧
    (∫ x, (changeQ g x - changeQ h x)^2 ∂μ)^2 ≤ 16*C^3*L₂^3 := by
  have hB : 0 < B := by linarith
  have hA : 0 < effectiveFloor η h₀ β B := by
    unfold effectiveFloor
    exact lt_min (by positivity) (by positivity)
  have lo : ∀ᵐ s ∂μ, 0 ≤ g s + h s := by
    filter_upwards [hn,href] with s hl hu
    exact hl.trans hu
  have hmom := effective_moment hG hn hη hηm hm1 hmτ hmin hβ shape hfloor B
  exact tail_joint_rates hg hh lo hi hβ hβB hA (min_le_right _ _)
    (hmom.trans (kernelMoment_mono hG (hg.add'' hh) href))
    (hfloor.trans (tailMass_mono hG (hg.add'' hh) href τ))
    (hη.trans_le hηm) hmτ ht hsign hlimit he hv hd hd0 hη hηm

end Canc
