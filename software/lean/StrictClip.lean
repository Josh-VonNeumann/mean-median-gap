import ClipReal

/-!
# Strict exposure and nonattainment

Equality for the test f forces equality for every upper truncation of f,
since its remainder is also increasing. Difference quotients in the
truncation height converge boundedly to upper indicators. Strict increase
then identifies the two quantiles at every integrated rank.
-/

noncomputable section
open MeasureTheory Filter Topology Set RankCone
open scoped InnerProductSpace

namespace Gram

def Strict (f : E) : Prop := ∃ q : ℝ → ℝ, StrictMonoOn q (Ioo 0 1) ∧ ⇑f =ᵐ[μ] q

theorem Strict.increasing {f : E} (hf : Strict f) : Increasing f := by
  obtain ⟨q, hm, hr⟩ := hf
  exact ⟨q, hm.monotoneOn, hr⟩

private theorem center_inc {u : E} (hi : Increasing u) :
    Inc k (u - ⟪tail 0,u⟫_ℝ • tail 0) := by
  obtain ⟨q, hm, hr⟩ := hi
  let c := ⟪tail 0,u⟫_ℝ
  refine inc_of_monotone (q := fun x => q x - c) ?_ ?_ ?_
  · exact fun _ hx _ hy hxy => sub_le_sub_right (hm hx hy hxy) _
  · have hz : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 → tail 0 x = 1 := indicatorConstLp_coeFn_mem
    filter_upwards [hr, hz, ae_interior, Lp.coeFn_sub u (c • tail 0),
      Lp.coeFn_smul c (tail 0)] with x hx ht hy h₁ h₂
    change (u - c • tail 0) x = _
    simp only [h₁, Pi.sub_apply, hx, h₂, Pi.smul_apply, smul_eq_mul, ht ⟨hy.1,hy.2.le⟩, mul_one]
  · rw [← inner_zero_test, inner_sub_right, real_inner_smul_right,
      inner_tail 0 0 le_rfl le_rfl zero_le_one]
    ring

private theorem increasing_support {u h g : E} (hi : Increasing u)
    (hh : Centered h) (hg : Centered g)
    (ho : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ⟪k t, h⟫_ℝ ≤ ⟪k t, g⟫_ℝ) :
    ⟪u, h⟫_ℝ ≤ ⟪u, g⟫_ℝ := by
  unfold Centered at hh hg
  simpa only [inner_sub_left, real_inner_smul_left, inner_zero_test, hh, hg,
    mul_zero, sub_zero] using test (center_inc hi) ho

private theorem trunc_equal {f h g : E} (hf : Increasing f)
    (hh : Centered h) (hg : Centered g)
    (ho : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ⟪k t, h⟫_ℝ ≤ ⟪k t, g⟫_ℝ)
    (he : ⟪f, g⟫_ℝ = ⟪f, h⟫_ℝ) (b : ℝ) :
    ⟪truncate f b 0, g⟫_ℝ = ⟪truncate f b 0, h⟫_ℝ := by
  obtain ⟨q, hm, hr⟩ := hf
  have hi : Increasing (truncate f b 0) := by
    refine ⟨fun x => min (q x) b, fun _ hx _ hy hxy => min_le_min_right _ (hm hx hy hxy), ?_⟩
    filter_upwards [hr, truncate_formula f b 0] with x hx ht
    rw [ht, hx, add_zero]
  have hj : Increasing (f - truncate f b 0) := by
    refine ⟨fun x => max (q x - b) 0, fun _ hx _ hy hxy =>
      max_le_max (sub_le_sub_right (hm hx hy hxy) _) le_rfl, ?_⟩
    filter_upwards [hr, truncate_formula f b 0, Lp.coeFn_sub f (truncate f b 0)] with x hx ht hu
    simp only [hu, Pi.sub_apply, ht, hx, add_zero]
    rcases le_total (q x) b with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have h₁ := increasing_support hi hh hg ho
  have h₂ := increasing_support hj hh hg ho
  rw [inner_sub_left, inner_sub_left] at h₂
  linarith only [h₁, h₂, he]

private def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private def ramp (x b : ℝ) (n : ℕ) : ℝ :=
  (min x (b + eps n) - min x b) / eps n

private theorem ramp_unit (x b : ℝ) (n : ℕ) : ramp x b n ∈ Icc (0 : ℝ) 1 := by
  have hd : 0 < eps n := by unfold eps; positivity
  refine ⟨div_nonneg (sub_nonneg.mpr (min_le_min le_rfl (le_add_of_nonneg_right hd.le))) hd.le,
    (div_le_one hd).mpr ?_⟩
  rw [sub_le_iff_le_add]
  rcases le_total x b with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left hd.le)
  · rw [min_eq_right h, add_comm (eps n)]
    exact min_le_right _ _

private theorem ramp_tendsto (x b : ℝ) :
    Tendsto (ramp x b) atTop (𝓝 (if b < x then (1:ℝ) else 0)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : b < x
  · have ht : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr h))] with n hn
    change eps n < x - b at hn
    have hd : 0 < eps n := by unfold eps; positivity
    rw [if_pos h, ramp, min_eq_right (by linarith : b + eps n ≤ x), min_eq_right h.le,
        add_sub_cancel_left, div_self hd.ne']
  · apply Eventually.of_forall
    intro n
    have hd : 0 < eps n := by unfold eps; positivity
    have hx := not_lt.mp h
    rw [if_neg h, ramp, min_eq_left (hx.trans (le_add_of_nonneg_right hd.le)),
      min_eq_left hx, sub_self, zero_div]

private theorem strict_tail {f w : E} (hf : Strict f)
    (he : ∀ b : ℝ, ⟪truncate f b 0, w⟫_ℝ = 0) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ⟪tail t, w⟫_ℝ = 0 := by
  obtain ⟨q, hm, hr⟩ := hf
  let b := q t
  let F := fun (n : ℕ) (x : ℝ) =>
    (⟪truncate f (b + eps n) 0 x, w x⟫_ℝ - ⟪truncate f b 0 x, w x⟫_ℝ) / eps n
  have hu (c : ℝ) : Integrable (fun x => ⟪truncate f c 0 x, w x⟫_ℝ) μ :=
    L2.integrable_inner (truncate f c 0) w
  have hi (n : ℕ) : Integrable (F n) μ := ((hu _).sub (hu _)).div_const _
  have heq (n : ℕ) : ∀ᵐ x ∂μ, F n x = ramp (f x) b n * w x := by
    filter_upwards [truncate_formula f (b + eps n) 0, truncate_formula f b 0] with x hx hy
    simp only [F, ramp, hx, hy, add_zero, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hdom : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖w x‖ := by
    intro n
    filter_upwards [heq n] with x hx
    have h := ramp_unit (f x) b n
    rw [hx, norm_mul, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop
      (𝓝 ((Ioc t 1).indicator (fun y => w y) x)) := by
    filter_upwards [ae_all_iff.mpr heq, ae_interior, hr] with x hx hy hz
    have ho : b < f x ↔ t < x := by rw [hz]; exact hm.lt_iff_lt ht hy
    simp_rw [hx]
    have hl := (ramp_tendsto (f x) b).mul (tendsto_const_nhds (x := w x))
    by_cases h : t < x
    · rw [indicator_of_mem (show x ∈ Ioc t 1 from ⟨h, hy.2.le⟩)]
      simpa only [if_pos (ho.mpr h), one_mul] using hl
    · rw [indicator_of_not_mem (show x ∉ Ioc t 1 from fun he' => h he'.1)]
      simpa only [if_neg (mt ho.mp h), zero_mul] using hl
  have hT := tendsto_integral_of_dominated_convergence (fun x => ‖w x‖)
    (fun n => (hi n).aestronglyMeasurable)
    ((Lp.memLp w).integrable fact_one_le_two_ennreal.elim).norm hdom hlim
  have hzero (n : ℕ) : (∫ x, F n x ∂μ) = 0 := by
    unfold F
    rw [integral_div, integral_sub (hu _) (hu _), ← L2.inner_def, ← L2.inner_def,
        he, he, sub_self, zero_div]
  simp only [hzero, integral_indicator measurableSet_Ioc] at hT
  rw [inner_tail_test]
  exact tendsto_nhds_unique hT tendsto_const_nhds

/-- Strict increase makes the supporting equality unique under integrated
tail order. The competitors may have atoms and unbounded support. -/
theorem strict_exposure {f h g : E} (hf : Strict f)
    (hh : Inc k h) (hg : Inc k g)
    (ho : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ⟪k t, h⟫_ℝ ≤ ⟪k t, g⟫_ℝ)
    (he : ⟪f, g⟫_ℝ = ⟪f, h⟫_ℝ) : g = h := by
  have hw : ∀ b : ℝ, ⟪truncate f b 0, g - h⟫_ℝ = 0 := by
    intro b
    rw [inner_sub_right, trunc_equal hf.increasing (inc_mean_zero hh) (inc_mean_zero hg)
      ho he, sub_self]
  have hrev : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ⟪k t, g⟫_ℝ ≤ ⟪k t, h⟫_ℝ := by
    intro t ht ht'
    by_cases hmem : t ∈ Ioo (0 : ℝ) 1
    · have hx := strict_tail hf hw t hmem
      rw [inner_sub_right] at hx
      rw [k, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        inner_zero_test, inner_zero_test, inc_mean_zero hg, inc_mean_zero hh]
      linarith
    · have heq : t = 0 ∨ t = 1 := by
        by_contra! hn
        exact hmem ⟨ht.lt_of_ne (Ne.symm hn.1), ht'.lt_of_ne hn.2⟩
      have hz : k t = 0 := by
        apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
        rw [inner_k t t ht le_rfl ht']
        rcases heq with rfl | rfl <;> ring
      rw [hz, inner_zero_left, inner_zero_left]
  have ha := test hg hrev
  have hb := test hh ho
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  have hc : 0 ≤ ⟪g - h, g - h⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at hc
  linarith only [ha, hb, hc]

private theorem attained_clip {f h : E} {δ a A : ℝ} (hf : Strict f)
    (hc : Centered f) (hi : Increasing h) (H : Clip k f h δ a)
    (ha : ⟪f, h⟫_ℝ = ‖f‖ ^ 2 - A) (v : ℝ) :
    v - ‖f‖ ^ 2 + 2 * A ∈ Prescribed.scores (comparison f δ) f v ↔ v = ‖h‖ ^ 2 := by
  apply (literal_data hf.increasing hc hi H).attained_iff ha
  intro g hg he
  have hg' := ((mem_comparison_iff hc).mp hg).2
  exact strict_exposure hf H.mem.1 hg'.1 (least inner_k H hg') he

/-- A strictly increasing benchmark attains the least upper bound only at
the minimum feasible squared norm. For larger levels there is no maximizer. -/
theorem attained_at_cutoff {f : E} (hf : Strict f) (hc : Centered f)
    {b δ : ℝ} (hb : (∫ x, max (f x - b) 0 ∂μ) = δ) (v : ℝ) :
    v - ‖f‖ ^ 2 + 2 * loss f b ∈ Prescribed.scores (comparison f δ) f v ↔
      v = ‖truncate f b δ‖ ^ 2 := by
  obtain ⟨q, hm, hr⟩ := hf.increasing
  obtain ⟨a, ha⟩ := clip_of_centered hm hr hc (truncate_formula f b δ)
    (truncate_centered hc hb)
  have hi := (data_at_cutoff hf.increasing hc hb).mem.1
  exact attained_clip hf hc hi ha (inner_truncate hc b δ) v

/-- The corresponding assertion at zero tolerance needs no finite cutoff. -/
theorem attained_zero {f : E} (hf : Strict f) (hc : Centered f) (v : ℝ) :
    v - ‖f‖ ^ 2 ∈ Prescribed.scores (comparison f 0) f v ↔ v = ‖f‖ ^ 2 := by
  have he : Clip k f f 0 1 := by
    refine ⟨zero_le_one, le_rfl, ⟨increasing_inc hf.increasing hc, ?_⟩, ?_, ?_⟩
    · intro t _ _
      simp
    · intro t _ _
      simp
    · intro t ht ht'
      rw [ht.antisymm ht']
  have ha : ⟪f, f⟫_ℝ = ‖f‖ ^ 2 - 0 := by rw [real_inner_self_eq_norm_sq, sub_zero]
  simpa only [mul_zero, add_zero] using attained_clip hf hc hf.increasing he ha v

end Gram
