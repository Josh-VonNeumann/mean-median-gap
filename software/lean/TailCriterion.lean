import Cancellation
import CancBranch
import CancIntegral
import CancVariance

/-!
# The weighted tail criterion, Section 5

S is the sum of the two slopes after the orientation in Section 3.1.
The input S may vanish on intervals. We use a lower bound on its tail
integral and a weighted moment. The optimizer alone supplies both
bounds in the paper. Divided differences are controlled by integrating
a truncated slope, without differentiating the potential.
-/
noncomputable section
open MeasureTheory Set Gram
namespace Canc

variable {S f : ℝ → ℝ} {A B β m τ t u : ℝ}

private theorem rank_ae : ∀ᵐ s ∂μ, s ∈ Ico (0 : ℝ) 1 := by
  have hr : ∀ᵐ s ∂μ, s ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hn : ∀ᵐ s ∂μ, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hr, hn] with s hs h
  exact ⟨hs.1.le, hs.2.lt_of_ne h⟩

def tailMass (S : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s, (1-s) * (Ioi u).indicator S s ∂μ

private theorem intTail (hS : Integrable S μ) (u : ℝ) :
    Integrable (fun s => (1-s) * (Ioi u).indicator S s) μ := by
  refine (hS.indicator measurableSet_Ioi).bdd_mul' (c := 1)
    (continuous_const.sub continuous_id).aestronglyMeasurable ?_
  filter_upwards [rank_ae] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
  exact sub_le_self _ hs.1

theorem tailMass_mono {G : ℝ → ℝ} (hG : Integrable G μ) (hS : Integrable S μ)
    (h : ∀ᵐ s ∂μ, G s ≤ S s) (u : ℝ) : tailMass G u ≤ tailMass S u := by
  refine integral_mono_ae (intTail hG u) (intTail hS u) ?_
  filter_upwards [rank_ae, h] with s hs he
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.2.le)
  simp only [indicator]
  split_ifs <;> simp [he]

private theorem adj_truncated (_hu : u ∈ Ico (0 : ℝ) 1) (hut : u ≤ t) :
    adj ((Ioi t).indicator S) u = u * tailMass S t / (1-u) := by
  unfold adj pot tailMass
  rw [← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : s ∈ Ioi t
  · rw [min_eq_left (hut.trans (le_of_lt h))]
    ring
  · simp [indicator,h]

/-- Integrating only over ranks above t gives a lower bound for every
divided difference ending at t. -/
theorem tail_secant (hS : Integrable S μ) (lo : ∀ᵐ s ∂μ, 0 ≤ S s)
    (hu : u ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hut : u ≤ t) :
    (t-u) * tailMass S t ≤ (1-u)*(1-t)*(adj S t - adj S u) := by
  have hs : ∀ᵐ s ∂μ, (Ioi t).indicator S s ≤ S s := by
    filter_upwards [lo] with s h
    simp only [indicator]
    split_ifs <;> simp [h]
  have h := adj_diff_le (hS.indicator measurableSet_Ioi) hS hs hu ht hut
  rw [adj_truncated ht le_rfl, adj_truncated hu hut] at h
  have h₁ := sub_pos.mpr hu.2
  have h₂ := sub_pos.mpr ht.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (mul_nonneg h₁.le h₂.le))
  apply le_of_eq
  field_simp
  ring

/-- The loss on a short interval to the right of the switch is at most
the interval length times the largest possible weighted slope there. -/
theorem tail_loss (hS : Integrable S μ) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hu : u ≤ 1) (hτu : τ ≤ u) :
    tailMass S τ - tailMass S u ≤ 2*B*(1-τ)*(u-τ) := by
  unfold tailMass
  rw [← integral_sub (intTail hS τ) (intTail hS u)]
  let C := 2*B*(1-τ)
  have ic : Integrable ((Ioc τ u).indicator (fun _ => C)) μ :=
    (integrable_const C).indicator measurableSet_Ioc
  calc
    _ ≤ ∫ s, (Ioc τ u).indicator (fun _ => C) s ∂μ := by
      refine integral_mono_ae ((intTail hS τ).sub' (intTail hS u)) ic ?_
      filter_upwards [rank_ae, hi] with s hs h
      simp only [indicator, mem_Ioi, mem_Ioc]
      by_cases h₁ : τ < s
      · by_cases h₂ : u < s
        · simp [h₁,h₂,not_le.mpr h₂]
        · simp only [h₁,h₂,not_lt.mp h₂, if_true, if_false, mul_zero, sub_zero,
                     and_self]
          rw [mul_comm]
          exact mul_le_mul h (by linarith only [h₁]) (sub_nonneg.mpr hs.2.le)
            (by positivity)
      · have h₂ := not_lt.mpr ((not_lt.mp h₁).trans hτu)
        simp [h₁,h₂]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
        measureReal_def, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc hτ hu),
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hτu)]
      exact mul_comm _ _

/-- The left estimate controls the distance to the switch with a factor
1-τ even if there is no uniform derivative bound on its left. -/
theorem tail_left (hS : Integrable S μ) (lo : ∀ᵐ s ∂μ, 0 ≤ S s)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (htτ : t ≤ τ)
    (hfloor : β*(1-τ)^2 ≤ tailMass S τ) :
    β*(1-τ)*(τ-t) ≤ (1-t)*(adj S τ - adj S t) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hτ.2)
  calc
    _ = (τ-t)*(β*(1-τ)^2) := by ring
    _ ≤ (τ-t)*tailMass S τ := mul_le_mul_of_nonneg_left hfloor (sub_nonneg.mpr htτ)
    _ ≤ _ := (tail_secant hS lo ht hτ htτ).trans_eq (by ring)

private theorem adj_mono (hS : Integrable S μ) (lo : ∀ᵐ s ∂μ, 0 ≤ S s)
    (hu : u ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hut : u ≤ t) :
    adj S u ≤ adj S t := by
  have z : ∀ᵐ s ∂μ, 2*(0:ℝ) ≤ S s := by simpa using lo
  have a := adj_diff_le (integrable_const _) hS z hu ht hut
  rw [adj_const _ ht, adj_const _ hu, zero_mul, zero_mul, sub_zero] at a
  exact sub_nonneg.mp a

/-- On the right use only the first β(1-τ)/(4B) ranks of the secant.
The remaining tail integral there is at least half the original lower bound. -/
theorem tail_right (hS : Integrable S μ) (lo : ∀ᵐ s ∂μ, 0 ≤ S s)
    (hi : ∀ᵐ s ∂μ, S s ≤ 2*B) (hβ : 0 < β) (hβB : β ≤ B/2)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hτt : τ ≤ t)
    (hfloor : β*(1-τ)^2 ≤ tailMass S τ) :
    β^2/(8*B)*(t-τ) ≤ adj S t - adj S τ := by
  have hB : 0 < B := by linarith
  let u := min t (τ+β*(1-τ)/(4*B))
  have hq := sub_pos.mpr hτ.2
  have hτu : τ ≤ u := le_min hτt (le_add_of_nonneg_right (by positivity))
  have hut : u ≤ t := min_le_left _ _
  have hu : u ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.trans hτu,hut.trans_lt ht.2⟩
  have hseg : (u-τ)*(4*B) ≤ β*(1-τ) := by
    rw [← le_div_iff₀ (by positivity)]
    linarith only [show u ≤ τ + β*(1-τ)/(4*B) from min_le_right _ _]
  have hrem : β/2 * (1-τ)^2 ≤ tailMass S u := by
    linarith only [hfloor, tail_loss hS hi hB.le hτ.1 hu.2.le hτu,
      mul_le_mul_of_nonneg_left hseg hq.le]
  have hcur : β/2 * (u-τ) ≤ adj S u - adj S τ := by
    apply le_of_mul_le_mul_left _ (mul_pos hq (sub_pos.mpr hu.2))
    calc
      _ = (u-τ) * (β/2 * ((1-τ)*(1-u))) := by ring
      _ ≤ (u-τ) * (β/2 * (1-τ)^2) := by
        have hc : (1-τ)*(1-u) ≤ (1-τ)^2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_left hτu 1) hq.le
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc (by positivity)) (sub_nonneg.mpr hτu)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hrem (sub_nonneg.mpr hτu)).trans
        (tail_secant hS lo hτ hu hτu)
  have hs : β/(4*B) * (t-τ) ≤ u-τ := by
    rw [le_sub_iff_add_le]
    refine le_min ?_ ?_
    · have hc : β/(4*B) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hτt)]
    · rw [div_mul_eq_mul_div, add_comm]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le τ) hβ.le)
        (by positivity))
  calc
    _ = β/2 * (β/(4*B) * (t-τ)) := by ring
    _ ≤ β/2 * (u-τ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := hcur.trans (sub_le_sub_right (adj_mono hS lo hu ht hut) _)

/-- This moment may be positive when S vanishes on whole intervals. -/
def kernelMoment (S : ℝ → ℝ) : ℝ := ∫ s, s * (1-s) * S s ∂μ

private theorem intKernelMoment (hS : Integrable S μ) :
    Integrable (fun s => s * (1-s) * S s) μ := by
  refine hS.bdd_mul' (c := 1)
    (continuous_id.mul (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  filter_upwards [rank_ae] with s hs
  have hw := sub_nonneg.mpr hs.2.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.1 hw)]
  exact (mul_le_of_le_one_left hw hs.2.le).trans (sub_le_self _ hs.1)

theorem kernelMoment_mono {G : ℝ → ℝ} (hG : Integrable G μ) (hS : Integrable S μ)
    (h : ∀ᵐ s ∂μ, G s ≤ S s) : kernelMoment G ≤ kernelMoment S := by
  refine integral_mono_ae (intKernelMoment hG) (intKernelMoment hS) ?_
  filter_upwards [rank_ae, h] with s hs he
  exact mul_le_mul_of_nonneg_left he (mul_nonneg hs.1 (sub_nonneg.mpr hs.2.le))

theorem moment_pot_lower (hS : Integrable S μ) (lo : ∀ᵐ s ∂μ, 0 ≤ S s)
    (hmom : A ≤ kernelMoment S) (ht : t ∈ Icc (0:ℝ) 1) :
    A*t*(1-t) ≤ pot S t := by
  calc
    _ ≤ (t*(1-t))*kernelMoment S := by
      have h := mul_le_mul_of_nonneg_left hmom (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
      linarith only [h]
    _ ≤ _ := by
      rw [kernelMoment, ← integral_const_mul]
      refine integral_mono_ae ((intKernelMoment hS).const_mul _) (pot_integrable hS ht) ?_
      filter_upwards [rank_ae, lo] with s hs he
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ he
      rcases le_total t s with h | h
      · rw [min_eq_left h]
        have p := mul_le_of_le_one_left hs.1 (sub_le_self 1 ht.1)
        have hp := mul_le_of_le_one_right ht.1 (p.trans hs.2.le)
        linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hs.2.le)]
      · rw [min_eq_right h]
        have p := mul_le_of_le_one_left ht.1 (sub_le_self 1 hs.1)
        have hp := mul_le_of_le_one_right hs.1 (p.trans ht.2)
        linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr ht.2)]

private theorem adj_limits (hS : Integrable S μ) (lo : ∀ᵐ s ∂μ, 0 ≤ S s)
    (hi : ∀ᵐ s ∂μ, S s ≤ 2*B) (hB : 0 ≤ B) (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ adj S t ∧ adj S t ≤ B := by
  have hr : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  have hl := adj_mono hS lo hr ht ht.1
  have hu := adj_upper hS hi hr ht ht.1
  have hz : adj S 0 = 0 := by simp [adj,pot_zero]
  rw [hz] at hl
  rw [hz, sub_zero, sub_zero] at hu
  exact ⟨hl, hu.trans (mul_le_of_le_one_right hB ht.2.le)⟩

private theorem pot_repr (S : ℝ → ℝ) (t : ℝ) :
    pot S t = (1-t)*adj S t := by
  by_cases h : t = 1
  · simp [h, pot_one]
  rw [adj, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]

private theorem zero_lip_ordered (hS : Integrable S μ) (lo : ∀ᵐ s ∂μ, 0 ≤ S s)
    (hi : ∀ᵐ s ∂μ, S s ≤ 2*B) (hB : 0 ≤ B)
    (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hut : u ≤ t) :
    |pot S t - pot S u| ≤ B*|t-u| := by
  rcases eq_or_lt_of_le hut with he | h
  · simp [he]
  have hu' : u ∈ Ico (0:ℝ) 1 := ⟨hu.1,h.trans_le ht.2⟩
  obtain ⟨hn,hmx⟩ := adj_limits hS lo hi hB hu'
  rw [abs_of_nonneg (sub_nonneg.mpr hut), pot_repr S u, pot_repr S t]
  rcases eq_or_lt_of_le ht.2 with he|ht'
  · rw [he,sub_self,zero_mul,zero_sub,abs_neg,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hn),mul_comm B]
    exact mul_le_mul_of_nonneg_left hmx (sub_nonneg.mpr hu.2)
  have ht'' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1,ht'⟩
  have hl := adj_mono hS lo hu' ht'' hut
  have hupper := adj_upper hS hi hu' ht'' hut
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hmx (sub_nonneg.mpr hut)]
  · linarith only [hupper,mul_nonneg ht.1 (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr hut) hn]

theorem zero_pot_lip (hS : Integrable S μ) (lo : ∀ᵐ s ∂μ, 0 ≤ S s)
    (hi : ∀ᵐ s ∂μ, S s ≤ 2*B) (hB : 0 ≤ B)
    (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    |pot S t - pot S u| ≤ B*|t-u| := by
  rcases le_total u t with h | h
  · exact zero_lip_ordered hS lo hi hB hu ht h
  · rw [abs_sub_comm, abs_sub_comm t u]
    exact zero_lip_ordered hS lo hi hB ht hu h

private theorem weak_weight_point {V D y : ℝ} (hA : 0 < A) (hab : A ≤ B)
    (hm : 0 < m) (hmτ : m ≤ τ) (hτ : τ < 1) (ht : t ∈ Ico (0:ℝ) 1)
    (hd : 0 < D) (hdb : D ≤ B) (hv : 0 ≤ V)
    (hleft : t ≤ τ → A*(1-τ)*(τ-t) ≤ (1-t)*(D - V/(1-t)))
    (hright : τ ≤ t → A*(t-τ) ≤ V/(1-t)-D)
    (pos : t < m ∨ τ < t → 0 ≤ y) (neg : m ≤ t → t ≤ τ → y ≤ 0) :
    A/B * (1-τ) / 2 * (near τ t * |y|) ≤ V*y/D - gapWeight m t*y := by
  by_cases hs : m ≤ t ∧ t ≤ τ
  · obtain ⟨hmt,htτ⟩ := hs
    have hB := hA.trans_le hab
    have hq := sub_pos.mpr hτ
    have hw := sub_pos.mpr ht.2
    have hn : near τ t ≤ τ-t := by
      have h : near τ t ≤ |t-τ| := (min_le_right _ _).trans (min_le_left _ _)
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htτ)] at h
    have hratio : A/B * (1-τ) / 2 * near τ t ≤ (1-t)-V/D := by
      calc
        _ ≤ A/B * (1-τ) / 2 * (τ-t) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        _ ≤ A/D * (1-τ) * (τ-t) := by
          have hdv := div_le_div_of_nonneg_left hA.le hd hdb
          have h' : A/B * (1-τ) / 2 ≤ A/D * (1-τ) := by
            have hp : 0 ≤ A/D * (1-τ) := by positivity
            linarith only [mul_le_mul_of_nonneg_right hdv hq.le,hp]
          exact mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr htτ)
        _ = A*(1-τ)*(τ-t)/D := by ring
        _ ≤ (1-t)*(D-V/(1-t))/D :=
          div_le_div_of_nonneg_right (hleft htτ) hd.le
        _ = _ := by field_simp; ring
    have hy := neg hmt htτ
    rw [gapWeight,if_neg (not_lt.mpr hmt),abs_of_nonpos hy,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hratio (neg_nonneg.mpr hy)).trans_eq ?_
    ring
  · exact weight_point hA hab hm hmτ hτ ht hd hdb hv
      (fun hl hr => (hs ⟨hl,hr⟩).elim) hright pos neg

/-- Weighted integral estimate in Theorem 5.1 for a switch below rank one.
The signs are common to both branches in oriented coordinates. -/
theorem tail_weighted_error {e δ : ℝ} (hf : Integrable f μ) (hS : Integrable S μ)
    (lo : ∀ᵐ s ∂μ, 0 ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (hβ : 0 < β) (hβB : β ≤ B/2) (hA : 0 < A) (ha : A ≤ β^2/(8*B))
    (hmom : A ≤ kernelMoment S) (hfloor : β*(1-τ)^2 ≤ tailMass S τ)
    (hm : 0 < m) (hmτ : m ≤ τ) (hτ : τ < 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ f t) ∧ (m ≤ t → t ≤ τ → f t ≤ 0))
    (he : 0 ≤ e) (hv : |∫ t, pot S t * f t ∂μ| ≤ A * e)
    (hd : -(∫ t, gapWeight m t * f t ∂μ) ≤ δ) :
    A/B * (1-τ) / 2 * error τ f ≤ δ + e/m := by
  have hB : 0 < B := by linarith
  have hAβ : A ≤ β := by
    refine ha.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    nlinarith
  have hab : A ≤ B := hAβ.trans (by linarith)
  have hs : τ ∈ Ico (0 : ℝ) 1 := ⟨hm.le.trans hmτ, hτ⟩
  have hmin : A*m ≤ adj S τ := by
    refine (mul_le_mul_of_nonneg_left hmτ hA.le).trans ?_
    exact (le_div_iff₀ (sub_pos.mpr hτ)).mpr
      (moment_pot_lower hS lo hmom ⟨hs.1,hτ.le⟩)
  have hD := (mul_pos hA hm).trans_le hmin
  have hmax := (adj_limits hS lo hi hB.le hs).2
  have iV := test_integrable hf hB.le (pot_zero S)
    (fun _ ht _ hu => zero_pot_lip hS lo hi hB.le ht hu)
  have ig := gap_integrable hf m
  have hvar : (∫ t, pot S t * f t ∂μ) / adj S τ ≤ e/m := by
    rw [div_le_div_iff₀ hD hm]
    calc
      _ ≤ A*e*m := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hv) hm.le
      _ = e * (A*m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmin he
  calc
    _ ≤ (∫ t, pot S t * f t ∂μ) / adj S τ - ∫ t, gapWeight m t * f t ∂μ := by
      rw [error, ← integral_const_mul, ← integral_div, ← integral_sub (iV.div_const _) ig]
      refine integral_mono_ae ((near_integrable hf τ).const_mul _)
        ((iV.div_const _).sub' ig) ?_
      filter_upwards [rank_ae, hsign] with t ht h
      have hn := moment_pot_lower hS lo hmom (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩)
      have hp := (mul_nonneg (mul_nonneg hA.le ht.1) (sub_nonneg.mpr ht.2.le)).trans hn
      refine weak_weight_point hA hab hm hmτ hτ ht hD hmax hp ?_ ?_ h.1 h.2
      · intro htτ
        have h₁ := mul_le_mul_of_nonneg_right hAβ (sub_nonneg.mpr hτ.le)
        exact (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr htτ)).trans
          (tail_left hS lo hs ht htτ hfloor)
      · intro hτt
        exact (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hτt)).trans
          (tail_right hS lo hi hβ hβB hs ht hτt hfloor)
    _ ≤ _ := by linarith only [hd, hvar]

/-- The test correction at an arbitrary switch only needs a weighted
moment lower bound on the sum of the slopes. -/
theorem moment_cancellation {e : ℝ}
    (hf : Integrable f μ) (hS : Integrable S μ)
    (hA : 0 < A) (hB : 0 ≤ B)
    (lo : ∀ᵐ s ∂μ, 0 ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (hmom : A ≤ kernelMoment S) (ht : τ ∈ Icc (0:ℝ) 1)
    (hv : |∫ t, pot S t * f t ∂μ| ≤ A * e) :
    (∫ x, |changeQ f x| ∂μ) ≤ (2 + 2*B/A) * error τ f + 2*e := by
  obtain ⟨u, hu, hb, heq⟩ := changeQ_dual hf
  rw [heq]
  refine (le_abs_self _).trans ?_
  exact project_test (D := dual u) (V := pot S) hf hA hB ht
    (dual_zero u) (dual_one u) (pot_zero S) (pot_one S)
    (fun _ hx _ hy => dual_lip hu hb hx hy)
    (fun _ hx _ hy => zero_pot_lip hS lo hi hB hx hy)
    (dual_bound hu hb ht) (moment_pot_lower hS lo hmom ht) hv

/-- Upper bound for the centered L¹ discrepancy under two tolerances.
The domain includes both branches after reflection and exchange when needed.
The endpoint τ = 1 uses a separate estimate in the paper. -/
theorem tail_switch_bound {g h : ℝ → ℝ} {e δ : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (lo : ∀ᵐ s ∂μ, 0 ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hβ : 0 < β) (hβB : β ≤ B/2) (hA : 0 < A) (ha : A ≤ β^2/(8*B))
    (hmom : A ≤ kernelMoment (fun s => g s + h s))
    (hfloor : β*(1-τ)^2 ≤ tailMass (fun s => g s + h s) τ)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ < 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (he : 0 ≤ e) (hv : |energy g - energy h| ≤ A * e) (hd : deficit m g h ≤ δ) :
    let E₀ := (δ + e/m) / (A/B * (1-τ) / 2)
    error τ (fun t => g t - h t) ≤ E₀ ∧
    (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤ (2+2*B/A)*E₀ + 2*e := by
  intro E₀
  have hB : 0 < B := by linarith
  have hq := sub_pos.mpr ht
  have hv' : |∫ t, pot (fun s => g s + h s) t * (g t - h t) ∂μ| ≤ A * e := by
    rw [variance_identity hg hh]
    exact hv
  have he₀ : error τ (fun t => g t - h t) ≤ E₀ := by
    unfold E₀
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact tail_weighted_error (hg.sub' hh) (hg.add'' hh) lo hi hβ hβB hA ha hmom
      hfloor hm hmτ ht hsign he hv' hd
  refine ⟨he₀,?_⟩
  simp_rw [← changeQ_sub hg hh]
  exact (moment_cancellation (hg.sub' hh) (hg.add'' hh) hA hB.le lo hi hmom
    ⟨hm.le.trans hmτ,ht.le⟩ hv').trans (add_le_add
      (mul_le_mul_of_nonneg_left he₀ (by positivity)) le_rfl)
end Canc
