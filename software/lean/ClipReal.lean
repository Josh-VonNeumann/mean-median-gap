import Monotone
import Clipped
import Cutoff

/-!
# Clipping in real L² on the rank interval

This module connects the pointwise clipping formula to contact and affinity
of the integrated tails. Endpoint ranks and intervals of constant quantile
values are allowed.
-/
noncomputable section
open MeasureTheory Filter Topology Set RankCone
open scoped InnerProductSpace

namespace Gram

private theorem integ (u : E) : Integrable (fun x => u x) μ :=
  (Lp.memLp u).integrable fact_one_le_two_ennreal.elim

private theorem upper_const (t c : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∫ _x in Ioc t 1, c ∂μ) = (1 - t) * c := by
  rw [setIntegral_const, smul_eq_mul, measureReal_def,
    Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Ioc_left ht),
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht')]

private theorem whole_const (c : ℝ) : (∫ _x, c ∂μ) = c := by
  rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Ioc]
  simp

private theorem lower_integral {u : E} (hc : (∫ x, u x ∂μ) = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (δ : ℝ) :
    (∫ x in (Ioc t 1)ᶜ, u x + δ ∂μ) = -(⟪k t, u⟫_ℝ - t * δ) := by
  have hi : Integrable (fun x => u x + δ) μ := (integ u).add (integrable_const δ)
  rw [setIntegral_compl measurableSet_Ioc hi,
    integral_add (integ u) (integrable_const δ),
    integral_add (integ u).integrableOn (integrable_const δ),
    upper_const t δ ht ht', whole_const, inner_k_test, hc]
  ring

/-- Every centered shifted truncation of a centered monotone quantile
satisfies the geometric clipping conditions at some rank a. -/
theorem clip_of_centered {f h : E} {q : ℝ → ℝ} {b δ : ℝ}
    (hm : MonotoneOn q (Ioo 0 1)) (hr : ⇑f =ᵐ[μ] q)
    (hc : (∫ x, f x ∂μ) = 0)
    (hh : ∀ᵐ x ∂μ, h x = min (f x) b + δ)
    (hz : (∫ x, h x ∂μ) = 0) : ∃ a, Clip k f h δ a := by
  obtain ⟨a, ha, ha'⟩ := crossing (fun x => b < q x)
    (fun _ hx _ hy hxy h => h.trans_le (hm hx hy hxy))
  have hi : Inc k h := by
    apply inc_of_monotone (q := fun x => min (q x) b + δ) _ _ hz
    · exact fun _ hx _ hy hxy => add_le_add_right (min_le_min_right _ (hm hx hy hxy)) _
    · filter_upwards [hh, hr] with x hx he
      rw [hx, he]
  have hend : ∀ t, a ≤ t → t ≤ 1 → ⟪k t, h⟫_ℝ = (1 - t) * (b + δ) := by
    intro t ht ht'
    rw [inner_k_test, hz, mul_zero, sub_zero, ← upper_const t (b + δ) (ha.1.trans ht) ht']
    apply setIntegral_congr_ae measurableSet_Ioc
    filter_upwards [hh, hr, ha'] with x hx he hgt
    intro hs
    rw [hx, he, min_eq_right (hgt.mpr (ht.trans_lt hs.1)).le]
  refine ⟨a, ha.1, ha.2, ⟨hi, ?_⟩, ?_, ?_⟩
  · intro t ht ht'
    have hle : (∫ x in (Ioc t 1)ᶜ, h x + 0 ∂μ) ≤ ∫ x in (Ioc t 1)ᶜ, f x + δ ∂μ := by
      refine integral_mono_ae ((integ h).add (integrable_const 0)).integrableOn
        ((integ f).add (integrable_const δ)).integrableOn (ae_restrict_of_ae ?_)
      filter_upwards [hh] with x hx
      simp only [hx, add_zero]
      exact add_le_add_right (min_le_left _ _) _
    rw [lower_integral hz ht ht', lower_integral hc ht ht'] at hle
    linarith only [hle]
  · intro t ht ht'
    have heq : (∫ x in (Ioc t 1)ᶜ, h x + 0 ∂μ) = ∫ x in (Ioc t 1)ᶜ, f x + δ ∂μ := by
      apply setIntegral_congr_ae measurableSet_Ioc.compl
      filter_upwards [hh, hr, ha', ae_interior] with x hx he hgt hs
      intro hx'
      have hle : q x ≤ b :=
        not_lt.mp fun h => hx' ⟨ht'.trans_lt (hgt.mp h), hs.2.le⟩
      rw [hx, he, min_eq_left hle, add_zero]
    rw [lower_integral hz ht (ht'.trans ha.2), lower_integral hc ht (ht'.trans ha.2)] at heq
    linarith only [heq]
  · intro t ht ht'
    rw [hend t ht ht', hend a le_rfl ha.2]
    ring


/-- An L² class admitting a nondecreasing representative on (0,1). -/
def Increasing (u : E) : Prop :=
  ∃ q : ℝ → ℝ, MonotoneOn q (Ioo 0 1) ∧ ⇑u =ᵐ[μ] q

def Centered (u : E) : Prop := (∫ x, u x ∂μ) = 0

/-- The actual comparison class, without prescribing variance yet. -/
def comparison (f : E) (δ : ℝ) : Set E :=
  {g | Increasing g ∧ Centered g ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
       (∫ x in Ioc t 1, f x ∂μ) - t * δ ≤ ∫ x in Ioc t 1, g x ∂μ}

theorem increasing_inc {f : E} (hi : Increasing f) (hc : Centered f) :
    Inc k f := by
  obtain ⟨_, hm, hr⟩ := hi
  exact inc_of_monotone hm hr hc

theorem mem_comparison_iff {f g : E} {δ : ℝ} (hc : Centered f) :
    g ∈ comparison f δ ↔ Increasing g ∧ g ∈ admissible k f δ := by
  unfold Centered at hc
  constructor
  · rintro ⟨hi, hz, ht⟩
    refine ⟨hi, increasing_inc hi hz, ?_⟩
    unfold Centered at hz
    intro t h₁ h₂
    simpa only [inner_k_test, hc, hz, mul_zero, sub_zero] using ht t h₁ h₂
  · rintro ⟨hi, hg⟩
    have hz := inc_mean_zero hg.1
    refine ⟨hi, hz, ?_⟩
    intro t h₁ h₂
    simpa only [inner_k_test, hc, hz, mul_zero, sub_zero] using hg.2 t h₁ h₂

private theorem increasing_ray {h : E} (hi : Increasing h) (n : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : Increasing (h + t • spike k n) := by
  obtain ⟨q, hm, hr⟩ := hi
  let r := rank n
  let p := fun x : ℝ => (if r < x then (1 : ℝ) else 0) - (1 - r)
  have hp : Monotone p := by
    intro x y hxy
    unfold p
    apply sub_le_sub_right
    split_ifs with hx hy
    · exact le_rfl
    · exact (hy (hx.trans_le hxy)).elim
    · exact zero_le_one
    · exact le_rfl
  refine ⟨fun x => q x + t * (factor n * p x), ?_, ?_⟩
  · intro x hx y hy hxy
    exact add_le_add (hm hx hy hxy) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hp hxy) (by unfold factor; positivity)) ht)
  · unfold spike
    filter_upwards [ae_interior, hr, Lp.coeFn_add h (t • factor n • k r),
        Lp.coeFn_smul t (factor n • k r), Lp.coeFn_smul (factor n) (k r),
        Lp.coeFn_sub (tail r) ((1-r) • tail 0), Lp.coeFn_smul (1-r) (tail 0),
        indicatorConstLp_coeFn (μ := μ) (p := 2)
          (hs := measurableSet_Ioc (a := r) (b := (1:ℝ))) (hμs := measure_ne_top μ _)
          (c := (1:ℝ)),
        indicatorConstLp_coeFn (μ := μ) (p := 2)
          (hs := measurableSet_Ioc (a := (0:ℝ)) (b := (1:ℝ))) (hμs := measure_ne_top μ _)
          (c := (1:ℝ))] with x hx hr' h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change tail r x = _ at h₆
    change tail 0 x = _ at h₇
    change (h + t • factor n • k r) x = _
    simp only [h₁, Pi.add_apply, hr', h₂, Pi.smul_apply, smul_eq_mul, h₃]
    simp only [k, h₄, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, h₅, h₆, h₇, indicator, mem_Ioc, hx.1, hx.2.le, and_true,
      if_true, mul_one, p]

/-- Restrict the geometric comparison proof to genuine quantiles. Only the
explicit spike rays are needed for sharpness. -/
theorem literal_data {f h : E} {δ a : ℝ}
    (hf : Increasing f) (hc : Centered f) (hi : Increasing h) (H : Clip k f h δ a) :
    Prescribed.Data (comparison f δ) f h (spike k) := by
  have d := RankCone.data Gram.inner_k (increasing_inc hf hc) H
  exact {
    support_f := fun g hg => d.support_f g ((mem_comparison_iff hc).mp hg).2
    support_h := fun g hg => d.support_h g ((mem_comparison_iff hc).mp hg).2
    unit := d.unit
    ray := fun n t ht => (mem_comparison_iff hc).mpr
      ⟨increasing_ray hi n t ht, d.ray n t ht⟩
    vanish := d.vanish
  }

private theorem excess_mem (f : E) (b : ℝ) :
    MemLp (fun x => max (f x - b) 0) 2 μ :=
  ((Lp.memLp f).sub (memLp_const b)).pos_part

/-- The shifted truncation, built directly in L². -/
def truncate (f : E) (b δ : ℝ) : E :=
  let e := fun x => max (f x - b) 0
  let h := fun x => f x - e x + δ
  have hmem : MemLp h 2 μ := ((Lp.memLp f).sub (excess_mem f b)).add (memLp_const δ)
  hmem.toLp h

private theorem truncate_raw (f : E) (b δ : ℝ) :
    ∀ᵐ x ∂μ, truncate f b δ x = f x - max (f x - b) 0 + δ :=
  MemLp.coeFn_toLp (((Lp.memLp f).sub (excess_mem f b)).add (memLp_const δ))

theorem truncate_formula (f : E) (b δ : ℝ) :
    ∀ᵐ x ∂μ, truncate f b δ x = min (f x) b + δ := by
  have he : ∀ᵐ x ∂μ, truncate f b δ x = f x - max (f x - b) 0 + δ :=
    truncate_raw f b δ
  filter_upwards [he] with x hx
  rw [hx]
  rcases le_total (f x) b with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]

theorem truncate_centered {f : E} {b δ : ℝ} (hc : Centered f)
    (hb : (∫ x, max (f x - b) 0 ∂μ) = δ) : Centered (truncate f b δ) := by
  have he : ∀ᵐ x ∂μ, truncate f b δ x = f x - max (f x - b) 0 + δ :=
    truncate_raw f b δ
  have hi := (excess_mem f b).integrable fact_one_le_two_ennreal.elim
  unfold Centered at *
  have hg : Integrable (fun x => f x - max (f x - b) 0) μ := (integ f).sub hi
  rw [integral_congr_ae he, integral_add hg (integrable_const δ),
    integral_sub (integ f) hi, hb, hc, whole_const]
  ring

/-- Correlation lost by clipping. -/
def loss (f : E) (b : ℝ) : ℝ := ∫ x, f x * max (f x - b) 0 ∂μ

theorem inner_truncate {f : E} (hc : Centered f) (b δ : ℝ) :
    ⟪f, truncate f b δ⟫_ℝ = ‖f‖ ^ 2 - loss f b := by
  let u := truncate f b δ
  have he : ∀ᵐ x ∂μ, u x = f x - max (f x - b) 0 + δ := truncate_raw f b δ
  have hw : ⟪f, f - u + δ • tail 0⟫_ℝ = loss f b := by
    rw [L2.inner_def, loss]
    apply integral_congr_ae
    have hz : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 → tail 0 x = 1 := indicatorConstLp_coeFn_mem
    filter_upwards [he, hz, ae_interior, Lp.coeFn_add (f-u) (δ • tail 0),
      Lp.coeFn_sub f u, Lp.coeFn_smul δ (tail 0)] with x hu ht hx h₁ h₂ h₃
    simp only [h₁, Pi.add_apply, h₂, Pi.sub_apply, h₃, Pi.smul_apply, smul_eq_mul,
      ht ⟨hx.1,hx.2.le⟩, hu, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  unfold Centered at hc
  rw [inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    real_inner_comm (tail 0) f, inner_zero_test, hc] at hw
  change ⟪f, u⟫_ℝ = _
  linarith only [hw]

/-- All ingredients of the sharp comparison for a realized threshold. -/
theorem data_at_cutoff {f : E} (hf : Increasing f) (hc : Centered f)
    {b δ : ℝ} (hb : (∫ x, max (f x - b) 0 ∂μ) = δ) :
    Prescribed.Data (comparison f δ) f (truncate f b δ) (spike k) := by
  obtain ⟨q, hm, hr⟩ := hf
  have hz := truncate_centered hc hb
  have hh := truncate_formula f b δ
  obtain ⟨a, ha⟩ := clip_of_centered hm hr hc hh hz
  refine literal_data ⟨q, hm, hr⟩ hc ?_ ha
  refine ⟨fun x => min (q x) b + δ, ?_, ?_⟩
  · exact fun _ hx _ hy hxy => add_le_add_right (min_le_min_right _ (hm hx hy hxy)) _
  · filter_upwards [hh, hr] with x hx he
    rw [hx, he]

/-- Exact range of feasible squared norms and sharp squared distance for
every threshold realizing the tolerance. -/
theorem prescribed_at_cutoff {f : E} (hf : Increasing f) (hc : Centered f)
    {b δ : ℝ} (hb : (∫ x, max (f x - b) 0 ∂μ) = δ) (v : ℝ) :
    ((∃ g ∈ comparison f δ, ‖g‖ ^ 2 = v) ↔ ‖truncate f b δ‖ ^ 2 ≤ v) ∧
    (‖truncate f b δ‖ ^ 2 ≤ v →
      IsLUB (Prescribed.scores (comparison f δ) f v) (v - ‖f‖ ^ 2 + 2 * loss f b)) := by
  have d := data_at_cutoff hf hc hb
  exact ⟨d.feasible_iff, d.sharp (inner_truncate hc b δ)⟩

/-- For each positive tolerance, one threshold serves all target variances. -/
theorem prescribed_positive {f : E} (hf : Increasing f) (hc : Centered f)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ b : ℝ, (∫ x, max (f x - b) 0 ∂μ) = δ ∧
      ∀ v : ℝ, ((∃ g ∈ comparison f δ, ‖g‖ ^ 2 = v) ↔ ‖truncate f b δ‖ ^ 2 ≤ v) ∧
        (‖truncate f b δ‖ ^ 2 ≤ v →
          IsLUB (Prescribed.scores (comparison f δ) f v) (v - ‖f‖ ^ 2 + 2 * loss f b)) := by
  obtain ⟨b, hb⟩ := cutoff_exists f hc hd
  exact ⟨b, hb, prescribed_at_cutoff hf hc hb⟩

/-- Zero tolerance, including unbounded f with no finite upper endpoint. -/
theorem prescribed_zero {f : E} (hf : Increasing f) (hc : Centered f) (v : ℝ) :
    ((∃ g ∈ comparison f 0, ‖g‖ ^ 2 = v) ↔ ‖f‖ ^ 2 ≤ v) ∧
    (‖f‖ ^ 2 ≤ v →
      IsLUB (Prescribed.scores (comparison f 0) f v) (v - ‖f‖ ^ 2)) := by
  have he : Clip k f f 0 1 := by
    refine ⟨zero_le_one, le_rfl, ⟨increasing_inc hf hc, ?_⟩, ?_, ?_⟩
    · intro t _ _
      simp
    · intro t _ _
      simp
    · intro t ht ht'
      rw [ht.antisymm ht']
  have d := literal_data hf hc hf he
  have ha : ⟪f, f⟫_ℝ = ‖f‖ ^ 2 - 0 := by rw [real_inner_self_eq_norm_sq, sub_zero]
  refine ⟨d.feasible_iff, fun hv => ?_⟩
  simpa only [mul_zero, add_zero] using d.sharp ha hv

end Gram
