import CancCeiling
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimizers in a normalized band of slopes

The rank interval carries Lebesgue measure. The band has width at most one
after normalization. The lower and upper bounds can vary measurably. No
positive lower bound on the width is needed for existence or uniqueness
of the optimizing slope up to null sets.
-/

noncomputable section
open MeasureTheory Set Gram Filter

namespace Canc
namespace Band

structure Bounds (a b : ℝ → ℝ) (A B : ℝ) : Prop where
  pos : 0 < A
  le : A ≤ B
  left : Integrable a μ
  right : Integrable b μ
  band : ∀ᵐ t ∂μ, A ≤ a t ∧ a t ≤ b t ∧ b t ≤ B ∧ b t - a t ≤ 1

def Fits (a b g : ℝ → ℝ) : Prop :=
  Integrable g μ ∧ ∀ᵐ t ∂μ, a t ≤ g t ∧ g t ≤ b t

/-- The first argument is the baseline and the second replaces it on (m,τ]. -/
def arc (a b : ℝ → ℝ) (m τ : ℝ) : ℝ → ℝ :=
  (Ioc m τ).piecewise b a

def score (m : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ t, gapWeight m t * g t ∂μ

def BestAt (a b : ℝ → ℝ) (m v : ℝ) (h : ℝ → ℝ) : Prop :=
  Fits a b h ∧ energy h = v ∧ ∀ g, Fits a b g → energy g = v →
    score m g ≤ score m h ∧ (score m h ≤ score m g → g =ᵐ[μ] h)

def turn (g : ℝ → ℝ) : ℝ → ℝ := fun t => g (1-t)

def upperArc (a b : ℝ → ℝ) (m τ : ℝ) : ℝ → ℝ :=
  turn (arc (turn b) (turn a) (1-m) τ)

variable {a b g h : ℝ → ℝ} {A B m τ : ℝ}

private theorem seen : ∀ᵐ t ∂μ, t ∈ Ioc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

private theorem avoid (z : ℝ) : ∀ᵐ t ∂μ, t ≠ z := by rw [ae_iff]; simp

theorem Bounds.left_fits (H : Bounds a b A B) : Fits a b a := by
  refine ⟨H.left, ?_⟩
  filter_upwards [H.band] with t ht
  exact ⟨le_rfl, ht.2.1⟩

theorem Bounds.right_fits (H : Bounds a b A B) : Fits a b b := by
  refine ⟨H.right, ?_⟩
  filter_upwards [H.band] with t ht
  exact ⟨ht.2.1, le_rfl⟩

theorem Fits.arc_fits (hg : Fits a b g) (hh : Fits a b h) (m τ : ℝ) :
    Fits a b (arc g h m τ) := by
  refine ⟨Integrable.piecewise measurableSet_Ioc hh.1.integrableOn hg.1.integrableOn, ?_⟩
  filter_upwards [hg.2, hh.2] with t hx hy
  by_cases ht : t ∈ Ioc m τ
  · rw [arc, piecewise_eq_of_mem _ _ _ ht]
    exact hy
  · rw [arc, piecewise_eq_of_not_mem _ _ _ ht]
    exact hx

theorem Bounds.sum_lo (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h) :
    ∀ᵐ t ∂μ, 2*A ≤ g t + h t := by
  filter_upwards [H.band, hg.2, hh.2] with t ht hx hy
  linarith only [ht.1, hx.1, hy.1]

theorem Bounds.sum_hi (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h) :
    ∀ᵐ t ∂μ, g t + h t ≤ 2*B := by
  filter_upwards [H.band, hg.2, hh.2] with t ht hx hy
  linarith only [ht.2.2.1, hx.2, hy.2]

theorem Bounds.unit_diff (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h) :
    ∀ᵐ t ∂μ, |g t - h t| ≤ 1 := by
  filter_upwards [H.band, hg.2, hh.2] with t ht hx hy
  rw [abs_le]
  constructor <;> linarith only [ht.2.2.2, hx.1, hx.2, hy.1, hy.2]

theorem lower_sign (hg : Fits a b g) (m τ : ℝ) :
    ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - arc a b m τ t) ∧
      (m ≤ t → t ≤ τ → g t - arc a b m τ t ≤ 0) := by
  filter_upwards [hg.2, avoid m] with t ht hne
  constructor
  · intro hx
    have ho : t ∉ Ioc m τ := fun hi => hx.elim
      (fun hl => (not_lt_of_ge hi.1.le) hl) (fun hr => (not_lt_of_ge hi.2) hr)
    rw [arc, piecewise_eq_of_not_mem _ _ _ ho]
    exact sub_nonneg.mpr ht.1
  · intro hx hy
    have hi : t ∈ Ioc m τ := ⟨hx.lt_of_ne hne.symm, hy⟩
    rw [arc, piecewise_eq_of_mem _ _ _ hi]
    exact sub_nonpos.mpr ht.2

theorem upper_sign (hg : Fits a b g) (m τ : ℝ) :
    ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ arc b a m τ t - g t) ∧
      (m ≤ t → t ≤ τ → arc b a m τ t - g t ≤ 0) := by
  filter_upwards [hg.2, avoid m] with t ht hne
  constructor
  · intro hx
    have ho : t ∉ Ioc m τ := fun hi => hx.elim
      (fun hl => (not_lt_of_ge hi.1.le) hl) (fun hr => (not_lt_of_ge hi.2) hr)
    rw [arc, piecewise_eq_of_not_mem _ _ _ ho]
    exact sub_nonneg.mpr ht.2
  · intro hx hy
    have hi : t ∈ Ioc m τ := ⟨hx.lt_of_ne hne.symm, hy⟩
    rw [arc, piecewise_eq_of_mem _ _ _ hi]
    exact sub_nonpos.mpr ht.1

theorem deficit_score (hg : Integrable g μ) (hh : Integrable h μ) (m : ℝ) :
    deficit m g h = score m h - score m g := by
  unfold deficit score
  simp_rw [mul_sub]
  rw [integral_sub (gap_integrable hg m) (gap_integrable hh m), neg_sub]

private theorem scale_zero (hmτ : m ≤ τ) (ht : τ ≤ 1) :
    scaleSq m τ 0 0 = 0 := by
  have hz := sub_nonneg.mpr hmτ
  rcases ht.lt_or_eq with ht|ht
  · simp [scaleSq, ht, min_eq_right (le_min (sq_nonneg (1-τ)) hz)]
  · subst τ
    simp [scaleSq, min_eq_left hz]

private theorem mass_zero (hg : Integrable g μ) (hh : Integrable h μ)
    (hz : (∫ t, |g t - h t| ∂μ)^2 ≤ 0) : g =ᵐ[μ] h := by
  have h0 := le_antisymm hz (sq_nonneg _)
  have hp : (∫ t, |g t - h t| ∂μ) = 0 := sq_eq_zero_iff.mp h0
  have hi : Integrable (fun t => |g t - h t|) μ := (hg.sub' hh).abs
  have he := (integral_eq_zero_iff_of_nonneg (fun t => abs_nonneg _) hi).mp hp
  filter_upwards [he] with t ht
  change |g t - h t| = 0 at ht
  exact sub_eq_zero.mp (abs_eq_zero.mp ht)

theorem score_congr (he : g =ᵐ[μ] h) (m : ℝ) : score m g = score m h := by
  apply integral_congr_ae
  filter_upwards [he] with t ht
  exact congrArg (fun z => gapWeight m t * z) ht

/-- The variance, sign and band hypotheses alone force a strict score loss
for every distinct competitor in the oriented coordinates. -/
theorem oriented_optimum (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hv : energy g = energy h) :
    score m g ≤ score m h ∧ (score m h ≤ score m g → g =ᵐ[μ] h) := by
  have he : score m h ≤ score m g → g =ᵐ[μ] h := by
    intro hge
    have hd : deficit m g h ≤ 0 := by rw [deficit_score hg.1 hh.1]; exact sub_nonpos.mpr hge
    have hv0 : |energy g - energy h| ≤ A * 0 := by simp [hv]
    have hz := (joint_rates hg.1 hh.1 H.pos H.le (H.sum_lo hg hh) (H.sum_hi hg hh)
      hm hmτ ht hsign (H.unit_diff hg hh) le_rfl hv0 hd le_rfl hm le_rfl (hmτ.trans ht)).1
    rw [scale_zero hmτ ht, mul_zero] at hz
    exact mass_zero hg.1 hh.1 hz
  refine ⟨?_, he⟩
  rcases le_total (score m g) (score m h) with hle|hge
  · exact hle
  · exact (score_congr (he hge) m).le

theorem lower_best (H : Bounds a b A B) (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1) :
    BestAt a b m (energy (arc a b m τ)) (arc a b m τ) := by
  have hh := H.left_fits.arc_fits H.right_fits m τ
  exact ⟨hh, rfl, fun g hg hv => oriented_optimum H hg hh hm hmτ ht (lower_sign hg m τ) hv⟩

/-! ## Reflection and the second branch -/

theorem turn_turn (g : ℝ → ℝ) : turn (turn g) = g := by
  funext t
  simp [turn]

theorem turn_ae {p : ℝ → Prop} (hp : ∀ᵐ t ∂μ, p t) :
    ∀ᵐ t ∂μ, p (1-t) := by
  letI : (volume : Measure ℝ).IsNegInvariant := by
    constructor
    rw [Measure.neg_def]
    simpa using Real.map_volume_mul_left (show (-1:ℝ) ≠ 0 by norm_num)
  have hall := (ae_restrict_iff' measurableSet_Ioc).mp hp
  have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).quasiMeasurePreserving.ae hall
  filter_upwards [ae_restrict_of_ae h, avoid 1, seen] with t ht h1 hu
  exact ht ⟨sub_pos.mpr (hu.2.lt_of_ne h1), sub_le_self 1 hu.1.le⟩

theorem turn_integrable (hg : Integrable g μ) : Integrable (turn g) μ := by
  have hi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg
  simpa only [sub_zero, sub_self, turn] using ((hi.comp_sub_left 1).symm).1

theorem turn_integral (g : ℝ → ℝ) : (∫ t, g (1-t) ∂μ) = ∫ t, g t ∂μ := by
  rw [μ, ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
    intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]

theorem Bounds.reflect (H : Bounds a b A B) : Bounds (turn a) (turn b) A B :=
  ⟨H.pos, H.le, turn_integrable H.left, turn_integrable H.right, turn_ae (p := fun t => A ≤ a t ∧ a t ≤ b t ∧ b t ≤ B ∧ b t - a t ≤ 1) H.band⟩

theorem Fits.reflect (hg : Fits a b g) : Fits (turn a) (turn b) (turn g) :=
  ⟨turn_integrable hg.1, turn_ae (p := fun t => a t ≤ g t ∧ g t ≤ b t) hg.2⟩

theorem score_turn (g : ℝ → ℝ) (m : ℝ) : score (1-m) (turn g) = -score m g := by
  unfold score
  rw [← turn_integral (fun t => gapWeight m t * g t), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [avoid (1-m)] with t ht
  change gapWeight (1-m) t * g (1-t) = -(gapWeight m (1-t) * g (1-t))
  rcases lt_or_gt_of_ne ht with hl|hr
  · rw [gapWeight, if_pos hl, gapWeight, if_neg (show ¬1-t < m by linarith)]
    ring
  · rw [gapWeight, if_neg (not_lt.mpr hr.le), gapWeight, if_pos (show 1-t < m by linarith)]
    ring

theorem changeQ_turn (g : ℝ → ℝ) (x : ℝ) : changeQ (turn g) x = -changeQ g (1-x) := by
  change (∫ t, step t x * g (1-t) ∂μ) = -(∫ t, step t (1-x) * g t ∂μ)
  rw [← turn_integral (fun t => step t (1-x) * g t), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [avoid x] with t ht
  change step t x * g (1-t) = -(step (1-t) (1-x) * g (1-t))
  rcases lt_or_gt_of_ne ht with hl|hr
  · rw [step, if_pos hl, step, if_neg (show ¬1-t < 1-x by linarith)]
    ring
  · rw [step, if_neg (not_lt.mpr hr.le), step, if_pos (show 1-t < 1-x by linarith)]
    ring

theorem energy_turn (g : ℝ → ℝ) : energy (turn g) = energy g := by
  unfold energy
  simp_rw [changeQ_turn, neg_sq]
  exact turn_integral (fun x => (changeQ g x)^2)

theorem energy_congr (he : g =ᵐ[μ] h) : energy g = energy h := by
  have hx (x : ℝ) : changeQ g x = changeQ h x := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    exact congrArg (fun z => step t x * z) ht
  unfold energy
  simp_rw [hx]

theorem upper_fits (H : Bounds a b A B) (m τ : ℝ) : Fits a b (upperArc a b m τ) := by
  have h := (H.reflect.right_fits.arc_fits H.reflect.left_fits (1-m) τ).reflect
  rw [turn_turn, turn_turn] at h
  exact h

theorem upper_best (H : Bounds a b A B) (hm : m < 1) (hmτ : 1-m ≤ τ) (ht : τ ≤ 1) :
    BestAt a b m (energy (upperArc a b m τ)) (upperArc a b m τ) := by
  refine ⟨upper_fits H m τ, rfl, ?_⟩
  intro g hg hv
  have hh := upper_fits H m τ
  have hs := upper_sign hg.reflect (1-m) τ
  have hid : turn (upperArc a b m τ) = arc (turn b) (turn a) (1-m) τ := turn_turn _
  rw [← hid] at hs
  have hv' : energy (turn (upperArc a b m τ)) = energy (turn g) := by
    rw [energy_turn, energy_turn, hv]
  obtain ⟨hle, he⟩ := oriented_optimum H.reflect hh.reflect hg.reflect (sub_pos.mpr hm)
    hmτ ht hs hv'
  rw [score_turn, score_turn, neg_le_neg_iff] at hle he
  refine ⟨hle, fun hge => ?_⟩
  have hr : turn (turn (upperArc a b m τ)) =ᵐ[μ] turn (turn g) := turn_ae (p := fun t => turn (upperArc a b m τ) t = turn g t) (he hge)
  rw [turn_turn, turn_turn] at hr
  exact hr.symm

/-! ## Continuous arcs and existence on every variance slice -/

private theorem ordered_bound (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h)
    (m : ℝ) {u v : ℝ} (huv : u ≤ v) :
    |energy (arc g h m u) - energy (arc g h m v)| ≤ B * |u-v| := by
  let f := arc g h m u
  let k := arc g h m v
  have hf : Fits a b f := hg.arc_fits hh m u
  have hk : Fits a b k := hg.arc_fits hh m v
  have hb := H.pos.le.trans H.le
  have hlen : μ.real (Icc u v) ≤ v-u := by
    rw [← Real.volume_real_Icc_of_le huv, measureReal_def, Measure.restrict_apply measurableSet_Icc]
    exact measureReal_mono inter_subset_left (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have he : energy f - energy k = ∫ t, pot (fun s => f s + k s) t * (f t - k t) ∂μ :=
    (variance_identity hf.1 hk.1).symm
  change |energy f - energy k| ≤ _
  rw [he, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const B).indicator
    (measurableSet_Icc (a := u) (b := v))) ?_).trans ?_
  · filter_upwards [seen, H.unit_diff hf hk] with t ht hd
    by_cases hx : t ∈ Icc u v
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      obtain ⟨hl,hr⟩ := pot_bounds (S := fun s => f s + k s) H.pos (hf.1.add hk.1) (H.sum_lo hf hk) (H.sum_hi hf hk)
        (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le, ht.2⟩)
      have hp := (mul_nonneg (mul_nonneg H.pos.le ht.1.le) (sub_nonneg.mpr ht.2)).trans hl
      rw [abs_of_nonneg hp]
      exact (mul_le_of_le_one_right hp hd).trans
        (hr.trans ((mul_le_of_le_one_right (mul_nonneg hb ht.1.le)
          (sub_le_self _ ht.1.le)).trans (mul_le_of_le_one_right hb ht.2)))
    · have ho : t ∈ Ioc m u ↔ t ∈ Ioc m v := by
        refine ⟨fun ht => ⟨ht.1, ht.2.trans huv⟩, fun hv => ⟨hv.1, ?_⟩⟩
        exact le_of_not_gt fun hlt => hx ⟨hlt.le,hv.2⟩
      have hfk : f t = k t := by
        by_cases hmem : t ∈ Ioc m u
        · exact (piecewise_eq_of_mem _ h g hmem).trans (piecewise_eq_of_mem _ h g (ho.mp hmem)).symm
        · exact (piecewise_eq_of_not_mem _ h g hmem).trans
            (piecewise_eq_of_not_mem _ h g (mt ho.mpr hmem)).symm
      rw [hfk, sub_self, mul_zero, norm_zero, indicator_of_not_mem hx]
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact mul_le_mul_of_nonneg_left hlen hb

theorem arc_continuous (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h) (m : ℝ) :
    Continuous (fun τ => energy (arc g h m τ)) := by
  have hl : LipschitzWith ⟨B,H.pos.le.trans H.le⟩ (fun τ => energy (arc g h m τ)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total u v with huv|hvu
    · exact ordered_bound H hg hh m huv
    · rw [abs_sub_comm, abs_sub_comm u v]
      exact ordered_bound H hg hh m hvu
  exact hl.continuous


theorem arc_start (a b : ℝ → ℝ) (m : ℝ) : arc a b m m = a := by
  funext t
  exact piecewise_eq_of_not_mem _ _ _ (show t ∉ Ioc m m from fun h => (not_lt.mpr h.2) h.1)

theorem peak_match (a b : ℝ → ℝ) (m : ℝ) :
    upperArc a b m 1 =ᵐ[μ] arc a b m 1 := by
  filter_upwards [seen, avoid m] with t ht hne
  rcases lt_or_gt_of_ne hne with hl|hr
  · have hu : 1-t ∈ Ioc (1-m) 1 := ⟨by linarith, sub_le_self _ ht.1.le⟩
    have hv : t ∉ Ioc m 1 := fun h => not_lt.mpr hl.le h.1
    change arc (turn b) (turn a) (1-m) 1 (1-t) = _
    rw [arc, piecewise_eq_of_mem _ _ _ hu, arc, piecewise_eq_of_not_mem _ _ _ hv]
    simp [turn]
  · have hu : 1-t ∉ Ioc (1-m) 1 := fun h => not_lt.mpr (sub_le_sub_left hr.le 1) h.1
    change arc (turn b) (turn a) (1-m) 1 (1-t) = _
    rw [arc, piecewise_eq_of_not_mem _ _ _ hu, arc,
        piecewise_eq_of_mem _ _ _ (show t ∈ Ioc m 1 from ⟨hr, ht.2⟩)]
    simp [turn]

/-- Existence and uniqueness at every prescribed energy between the two endpoints.
The output identifies the branch and supplies its actual switching rank. -/
theorem best_exists (H : Bounds a b A B) (hm : 0 < m) (hm1 : m < 1)
    {v : ℝ} (hv : energy a ≤ v) (hv' : v ≤ energy b) :
    (∃ τ ∈ Icc m 1, BestAt a b m v (arc a b m τ)) ∨
    (∃ τ ∈ Icc (1-m) 1, BestAt a b m v (upperArc a b m τ)) := by
  rcases le_total v (energy (arc a b m 1)) with h|h
  · left
    have hc := (arc_continuous H H.left_fits H.right_fits m).continuousOn
      (s := Icc m 1)
    have hs : energy (arc a b m m) ≤ v := by rwa [arc_start]
    obtain ⟨τ, ht, he⟩ := intermediate_value_Icc hm1.le hc (show v ∈ Icc _ _ from ⟨hs,h⟩)
    refine ⟨τ, ht, ?_⟩
    rw [← he]
    exact lower_best H hm ht.1 ht.2
  · right
    have hc : Continuous (fun τ => energy (upperArc a b m τ)) := by
      simp_rw [upperArc, energy_turn]
      exact arc_continuous H.reflect H.reflect.right_fits H.reflect.left_fits (1-m)
    have hs : v ≤ energy (upperArc a b m (1-m)) := by
      rw [upperArc, arc_start, turn_turn]
      exact hv'
    have hf : energy (upperArc a b m 1) ≤ v := by
      rw [energy_congr (peak_match a b m)]
      exact h
    obtain ⟨τ, ht, he⟩ := intermediate_value_Icc' (sub_le_self 1 hm.le) hc.continuousOn
      (show v ∈ Icc _ _ from ⟨hf,hs⟩)
    refine ⟨τ, ht, ?_⟩
    rw [← he]
    exact upper_best H hm1 ht.1 ht.2


/-! ## Exact mass of a tail and quadratic approach to the peak -/

private theorem profile_cont (c : ℝ) : Continuous (fun t : ℝ => c*t*(1-t)) :=
  (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)

private theorem tail_area (c : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (∫ t, (Ioc τ 1).indicator (fun s => c*s*(1-s)) t ∂μ) =
      (c/6) * (1-τ)^2 * (1+2*τ) := by
  rw [integral_indicator measurableSet_Ioc, μ,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left h0),
    ← intervalIntegral.integral_of_le h1]
  calc
    _ = (c/2 * 1^2 - c/3 * 1^3) - (c/2 * τ^2 - c/3 * τ^3) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => c/2 * t^2 - c/3 * t^3) ?_
        ((profile_cont c).intervalIntegrable τ 1)
      intro x _
      convert (((hasDerivAt_pow 2 x).const_mul (c/2)).sub
        ((hasDerivAt_pow 3 x).const_mul (c/3))) using 1
      norm_num
      ring
    _ = _ := by ring

private theorem int_paired (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h) :
    Integrable (fun t => pot (fun s => g s + h s) t * (g t - h t)) μ :=
  test_integrable (hg.1.sub hh.1) (H.pos.le.trans H.le) (pot_zero _)
    (fun _ hx _ hy => pot_lip H.pos (hg.1.add hh.1) (H.sum_lo hg hh) (H.sum_hi hg hh) hx hy)

private theorem pot_range (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    A*t*(1-t) ≤ pot (fun s => g s + h s) t ∧ pot (fun s => g s + h s) t ≤ B*t*(1-t) :=
  pot_bounds H.pos (hg.1.add hh.1) (H.sum_lo hg hh) (H.sum_hi hg hh) ⟨ht.1.le,ht.2⟩

theorem energy_mono (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h)
    (hle : h ≤ᵐ[μ] g) : energy h ≤ energy g := by
  apply sub_nonneg.mp
  unfold energy
  rw [← variance_identity hg.1 hh.1]
  refine integral_nonneg_of_ae ?_
  filter_upwards [seen, hle] with t ht hx
  have hn := (mul_nonneg (mul_nonneg H.pos.le ht.1.le) (sub_nonneg.mpr ht.2)).trans
    (pot_range H hg hh ht).1
  exact mul_nonneg hn (sub_nonneg.mpr hx)

theorem feasible_energy (H : Bounds a b A B) (hm : 0 < m) (hm1 : m < 1) (v : ℝ) :
    (∃ g, Fits a b g ∧ energy g = v) ↔ energy a ≤ v ∧ v ≤ energy b := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨energy_mono H hg H.left_fits (hg.2.mono fun _ ht => ht.1),
      energy_mono H H.right_fits hg (hg.2.mono fun _ ht => ht.2)⟩
  · rintro ⟨hv, hv'⟩
    rcases best_exists H hm hm1 hv hv' with ⟨τ, _, hh⟩|⟨τ, _, hh⟩
    · exact ⟨_,hh.1,hh.2.1⟩
    · exact ⟨_,hh.1,hh.2.1⟩

/-- If the slopes agree before τ and differ by at least w on the final
interval, their energy difference has order (1-τ)². -/
theorem tail_energy (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h)
    {w : ℝ} (hw : 0 < w) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (heq : ∀ᵐ t ∂μ, t ≤ τ → g t = h t)
    (hgap : ∀ᵐ t ∂μ, τ < t → w ≤ g t - h t) :
    A*w/6 * (1-τ)^2 ≤ |energy g - energy h| ∧
    |energy g - energy h| ≤ B/2 * (1-τ)^2 := by
  have hA := H.pos
  have hB := hA.trans_le H.le
  have hmono : h ≤ᵐ[μ] g := by
    filter_upwards [heq,hgap] with t ht hx
    rcases le_or_gt t τ with hs|hs
    · exact (ht hs).symm.le
    · exact sub_nonneg.mp (hw.le.trans (hx hs))
  rw [abs_of_nonneg (sub_nonneg.mpr (energy_mono H hg hh hmono))]
  unfold energy
  rw [← variance_identity hg.1 hh.1]
  have hi (c : ℝ) : Integrable ((Ioc τ 1).indicator (fun s => c*s*(1-s))) μ :=
    (show Integrable (fun s : ℝ => c*s*(1-s)) μ from
      (profile_cont c).integrableOn_Ioc).indicator measurableSet_Ioc
  constructor
  · calc
      _ ≤ A*w/6 * (1-τ)^2 * (1+2*τ) :=
        le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
      _ = _ := (tail_area (A*w) h0 h1).symm
      _ ≤ _ := by
        refine integral_mono_ae (hi _) (int_paired H hg hh) ?_
        filter_upwards [seen, heq, hgap] with t ht hs hd
        rcases le_or_gt t τ with hx|hx
        · rw [indicator_of_not_mem (show t ∉ Ioc τ 1 from fun h => not_lt.mpr hx h.1),
            hs hx, sub_self, mul_zero]
        · rw [indicator_of_mem (show t ∈ Ioc τ 1 from ⟨hx,ht.2⟩)]
          have hn := (mul_nonneg (mul_nonneg hA.le ht.1.le) (sub_nonneg.mpr ht.2)).trans
            (pot_range H hg hh ht).1
          rw [show A*w*t*(1-t) = A*t*(1-t)*w by ring]
          exact mul_le_mul (pot_range H hg hh ht).1 (hd hx) hw.le hn
  · calc
      _ ≤ ∫ t, (Ioc τ 1).indicator (fun s => B*s*(1-s)) t ∂μ := by
        refine integral_mono_ae (int_paired H hg hh) (hi _) ?_
        filter_upwards [seen, heq, H.unit_diff hg hh] with t ht hs hd
        rcases le_or_gt t τ with hx|hx
        · rw [indicator_of_not_mem (show t ∉ Ioc τ 1 from fun h => not_lt.mpr hx h.1),
            hs hx, sub_self, mul_zero]
        · rw [indicator_of_mem (show t ∈ Ioc τ 1 from ⟨hx,ht.2⟩)]
          have hn := (mul_nonneg (mul_nonneg hA.le ht.1.le) (sub_nonneg.mpr ht.2)).trans
            (pot_range H hg hh ht).1
          exact (mul_le_of_le_one_right hn ((le_abs_self _).trans hd)).trans (pot_range H hg hh ht).2
      _ = _ := tail_area B h0 h1
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left h1
          (show 0 ≤ B*(1-τ)^2 by positivity)]

theorem lower_distance (H : Bounds a b A B) (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    {w : ℝ} (hw : 0 < w) (hgap : ∀ᵐ t ∂μ, w ≤ b t - a t) :
    A*w/6 * (1-τ)^2 ≤ |energy (arc a b m τ) - energy (arc a b m 1)| ∧
    |energy (arc a b m τ) - energy (arc a b m 1)| ≤ B/2 * (1-τ)^2 := by
  rw [abs_sub_comm]
  refine tail_energy H (H.left_fits.arc_fits H.right_fits m 1)
    (H.left_fits.arc_fits H.right_fits m τ) hw (hm.le.trans hmτ) ht ?_ ?_
  · filter_upwards [seen] with t hs hx
    simp only [arc, Set.piecewise, mem_Ioc, hs.2, hx]
  · filter_upwards [seen,hgap] with t hs hd hx
    have hp := hmτ.trans_lt hx
    simpa only [arc, Set.piecewise, mem_Ioc, hs.2, not_le.mpr hx, hp, and_self,
      if_true, and_false, if_false] using hd

theorem upper_distance (H : Bounds a b A B) (hm : m < 1) (hmτ : 1-m ≤ τ) (ht : τ ≤ 1)
    {w : ℝ} (hw : 0 < w) (hgap : ∀ᵐ t ∂μ, w ≤ b t - a t) :
    A*w/6 * (1-τ)^2 ≤ |energy (upperArc a b m τ) - energy (arc a b m 1)| ∧
    |energy (upperArc a b m τ) - energy (arc a b m 1)| ≤ B/2 * (1-τ)^2 := by
  rw [← energy_congr (peak_match a b m), upperArc, upperArc, energy_turn, energy_turn]
  refine tail_energy H.reflect (H.reflect.right_fits.arc_fits H.reflect.left_fits (1-m) τ)
    (H.reflect.right_fits.arc_fits H.reflect.left_fits (1-m) 1) hw
    ((sub_nonneg.mpr hm.le).trans hmτ) ht ?_ ?_
  · filter_upwards [seen] with t hs hx
    simp only [arc, Set.piecewise, mem_Ioc, hs.2, hx]
  · have hr : ∀ᵐ t ∂μ, w ≤ turn b t - turn a t :=
      turn_ae (p := fun t => w ≤ b t - a t) hgap
    filter_upwards [seen,hr] with t hs hd hx
    have hp := hmτ.trans_lt hx
    simpa only [arc, Set.piecewise, mem_Ioc, hs.2, not_le.mpr hx, hp, and_self,
      if_true, and_false, if_false] using hd


/-! ## The lower branch under a variance ceiling -/

def BestBelow (a b : ℝ → ℝ) (m V : ℝ) (h : ℝ → ℝ) : Prop :=
  Fits a b h ∧ energy h ≤ V ∧ ∀ g, Fits a b g → energy g ≤ V →
    score m g ≤ score m h ∧ (score m h ≤ score m g → g =ᵐ[μ] h)

theorem lower_ceiling (H : Bounds a b A B) (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    {V : ℝ} (hv : energy (arc a b m τ) ≤ V) (hb : τ < 1 → V ≤ energy (arc a b m τ)) :
    BestBelow a b m V (arc a b m τ) := by
  let h := arc a b m τ
  have hh : Fits a b h := H.left_fits.arc_fits H.right_fits m τ
  refine ⟨hh, hv, ?_⟩
  intro g hg he
  have hge : score m h ≤ score m g → g =ᵐ[μ] h := by
    intro hle
    have hd : deficit m g h ≤ 0 := by rw [deficit_score hg.1 hh.1]; exact sub_nonpos.mpr hle
    have hz := (ceiling_rates hg.1 hh.1 H.pos H.le (H.sum_lo hg hh) (H.sum_hi hg hh)
      hm hmτ ht (lower_sign hg m τ) (H.unit_diff hg hh) (fun hp => he.trans (hb hp)) hd
      le_rfl (sub_nonneg.mpr (hmτ.trans ht)) hm le_rfl).1
    rw [scale_zero hmτ ht, mul_zero] at hz
    exact mass_zero hg.1 hh.1 hz
  refine ⟨?_, hge⟩
  rcases le_total (score m g) (score m h) with hle|hle
  · exact hle
  · exact (score_congr (hge hle) m).le

theorem ceiling_exists (H : Bounds a b A B) (hm : 0 < m) (hm1 : m ≤ 1)
    {V : ℝ} (hv : energy a ≤ V) :
    ∃ τ ∈ Icc m 1, BestBelow a b m V (arc a b m τ) ∧
      energy (arc a b m τ) = min V (energy (arc a b m 1)) := by
  rcases le_total (energy (arc a b m 1)) V with h|h
  · exact ⟨1, ⟨hm1,le_rfl⟩, lower_ceiling H hm hm1 le_rfl h
      (fun hx => (lt_irrefl _ hx).elim), (min_eq_right h).symm⟩
  · have hc := (arc_continuous H H.left_fits H.right_fits m).continuousOn (s := Icc m 1)
    have hs : energy (arc a b m m) ≤ V := by rwa [arc_start]
    obtain ⟨τ, ht, he⟩ := intermediate_value_Icc hm1 hc (show V ∈ Icc _ _ from ⟨hs,h⟩)
    exact ⟨τ, ht, lower_ceiling H hm ht.1 ht.2 he.le (fun _ => he.ge),
      he.trans (min_eq_left h).symm⟩

end Band
end Canc
