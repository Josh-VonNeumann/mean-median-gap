import CancRates
import Switch
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fixed levels, worst levels and moving witnesses

Write u³ = δ+e. All estimates are finite statements and the scale is the
square of L in the manuscript. Both moving-level implications hold with
explicit constants, including the cutoff beyond which they apply.
-/

noncomputable section
open Set MeasureTheory Gram
namespace Canc

/-- The exact fixed-interior formula once δ ≤ min(q³,qz). -/
theorem fixed_interior {m τ δ : ℝ} (_hd : 0 ≤ δ) (ht : τ < 1)
    (hs : δ ≤ (1-τ)^3) (hz : δ ≤ (1-τ)*(τ-m)) :
    scaleSq m τ δ 0 = δ/(1-τ) := by
  have hq := sub_pos.mpr ht
  simp only [scaleSq, if_pos ht, add_zero]
  apply min_eq_right
  apply le_min
  · refine le_trans (b := (1-τ)^2) ?_ ?_
    · rw [div_le_iff₀ hq]
      linarith only [hs]
    exact pow_le_pow_left₀ hq.le (le_add_of_nonneg_left (Real.sqrt_nonneg _)) _
  · rw [div_le_iff₀ hq]
    linarith only [hz]

theorem fixed_peak_scale {m δ : ℝ} (hd : 0 ≤ δ) (hz : δ ≤ 1-m) :
    scaleSq m 1 δ 0 = δ := by
  simp [scaleSq, Real.sq_sqrt hd, min_eq_left hz]

private theorem small_root {δ e u : ℝ} (_hd : 0 ≤ δ) (he : 0 ≤ e)
    (hu : 0 < u) (hs : δ+e = u^3) (h1 : u ≤ 1) : Real.sqrt δ ≤ u := by
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hu.le, by nlinarith only [hs, he, mul_nonneg (sq_nonneg u) (sub_nonneg.mpr h1)]⟩

/-- This bound is uniform in the actual switch, including τ = 1. -/
theorem uniform_scale {m τ δ e u : ℝ} (ht : τ ≤ 1)
    (hd : 0 ≤ δ) (he : 0 ≤ e) (hu : 0 < u) (hs : δ+e = u^3) (h1 : u ≤ 1) :
    scaleSq m τ δ e ≤ 4*u^2 := by
  by_cases hq : u ≤ 1-τ
  · have ht' : τ < 1 := by linarith
    unfold scaleSq
    rw [if_pos ht']
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr ht'), hs]
    nlinarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg u), pow_nonneg hu.le 3]
  · have hr := small_root hd he hu hs h1
    have ha : (Real.sqrt δ + (1-τ))^2 ≤ 4*u^2 := by
      have hn := Real.sqrt_nonneg δ
      nlinarith
    unfold scaleSq
    split_ifs
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans ha)
    · exact (min_le_left _ _).trans ha

/-- Levels at which L² reaches a fixed fraction of u² must move with u.
In particular the switch cannot be at the endpoint in this regime. -/
theorem window_necessary {m τ δ e u c : ℝ}
    (ht : τ ≤ 1) (he : 0 ≤ e) (hu : 0 < u) (hc : 0 < c)
    (hs : δ+e = u^3) (htiny : 4*u ≤ c^2)
    (hlarge : (c*u)^2 ≤ scaleSq m τ δ e) :
    c*u/2 ≤ 1-τ ∧ (1-τ)*c^2 ≤ u := by
  have hrt : Real.sqrt δ ≤ c*u/2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith only [hs, he, mul_le_mul_of_nonneg_right htiny (sq_nonneg u)]⟩
  have first : (c*u)^2 ≤ (Real.sqrt δ + (1-τ))^2 := by
    unfold scaleSq at hlarge
    split_ifs at hlarge
    · exact hlarge.trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact hlarge.trans (min_le_left _ _)
  have low : c*u/2 ≤ 1-τ := by
    have hnn := Real.sqrt_nonneg δ
    nlinarith only [ht, hnn, hrt, first, mul_pos hc hu]
  have hτ : τ < 1 := by nlinarith
  unfold scaleSq at hlarge
  rw [if_pos hτ] at hlarge
  have hsep := (le_div_iff₀ (sub_pos.mpr hτ)).mp (hlarge.trans (min_le_right _ _))
  refine ⟨low, le_of_mul_le_mul_right ?_ (sq_pos_of_pos hu)⟩
  linarith only [hsep, hs]

/-- Conversely, a two-sided window of ranks yields the worst scale.
The length condition keeps the split rank out of this window. -/
theorem window_sufficient {m τ δ e u c : ℝ}
    (he : 0 ≤ e) (hu : 0 < u) (hc : 0 < c)
    (hs : δ+e = u^3) (hl : c*u ≤ 1-τ) (hh : (1-τ)*c^2 ≤ u)
    (hz : (c*u)^2 ≤ τ-m) :
    (c*u)^2 ≤ scaleSq m τ δ e := by
  have ht : τ < 1 := by nlinarith
  unfold scaleSq
  rw [if_pos ht]
  refine le_min (le_min ?_ (by linarith)) ?_
  · exact pow_le_pow_left₀ (by positivity) (hl.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))) _
  · rw [le_div_iff₀ (sub_pos.mpr ht)]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg u), hs]

/-- A two-sided bound on the actual supremum over all switch positions. -/
theorem sup_scale {m δ e u : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ e)
    (hu : 0 < u) (hs : δ+e = u^3) (h1 : u ≤ 1) (hz : u+u^2 ≤ 1-m) :
    let scores := (fun τ => scaleSq m τ δ e) '' Icc m 1
    u^2 ≤ sSup scores ∧ sSup scores ≤ 4*u^2 := by
  intro scores
  have ub : ∀ z ∈ scores, z ≤ 4*u^2 := by
    rintro _ ⟨τ,hτ,rfl⟩
    exact uniform_scale hτ.2 hd he hu hs h1
  have ex : scaleSq m (1-u) δ e ∈ scores := ⟨1-u, ⟨by nlinarith, by linarith⟩,rfl⟩
  refine ⟨?_, csSup_le ⟨_,ex⟩ ub⟩
  have hx := window_sufficient (τ := 1-u) (m := m) he hu (show (0:ℝ) < 1 by norm_num)
    hs (by linarith) (by linarith) (by linarith)
  rw [one_mul] at hx
  exact hx.trans (le_csSup ⟨_,ub⟩ ex)

/-- Localization in variance coordinates given the quadratic path comparison. -/
theorem variance_window {m τ δ e u c d a b : ℝ}
    (ht : τ ≤ 1) (he : 0 ≤ e) (hu : 0 < u) (hc : 0 < c)
    (hs : δ+e = u^3) (htiny : 4*u ≤ c^2)
    (hlarge : (c*u)^2 ≤ scaleSq m τ δ e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlo : a*(1-τ)^2 ≤ d) (hhi : d ≤ b*(1-τ)^2) :
    a*(c*u/2)^2 ≤ d ∧ d*c^4 ≤ b*u^2 := by
  obtain ⟨hl,hr⟩ := window_necessary ht he hu hc hs htiny hlarge
  refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl 2) ha).trans hlo, ?_⟩
  calc
    _ ≤ b*(1-τ)^2*c^4 := mul_le_mul_of_nonneg_right hhi (by positivity)
    _ = b*((1-τ)*c^2)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg c)) hr 2) hb

theorem variance_window_converse {m τ δ e u c d a b : ℝ}
    (ht : τ ≤ 1) (he : 0 ≤ e) (hu : 0 < u) (hc : 0 < c)
    (hs : δ+e = u^3) (hz : (c*u)^2 ≤ τ-m)
    (ha : 0 < a) (hb : 0 < b) (hlo : a*(1-τ)^2 ≤ d) (hhi : d ≤ b*(1-τ)^2)
    (hl : b*(c*u)^2 ≤ d) (hh : d*c^4 ≤ a*u^2) :
    (c*u)^2 ≤ scaleSq m τ δ e := by
  have lo := le_of_mul_le_mul_left (hl.trans hhi) hb
  have hi : ((1-τ)*c^2)^2 ≤ u^2 := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hh, mul_le_mul_of_nonneg_right hlo (show 0 ≤ c^4 by positivity)]
  exact window_sufficient he hu hc hs (by nlinarith) (by nlinarith) hz

/-- Uniform normalized second-distance estimate, with no remaining q dependence. -/
theorem uniform_second {g h : ℝ → ℝ} {A B m τ e δ η : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |g t - h t| ≤ 1)
    (he : 0 ≤ e) (hv : |energy g - energy h| ≤ A*e) (hd : deficit m g h ≤ δ)
    (hd0 : 0 ≤ δ) (hη : 0 < η) (hηm : η ≤ m) (hs : 0 < δ+e) (hs1 : δ+e ≤ 1) :
    (∫ x, (changeQ g x - changeQ h x)^2 ∂μ)^2 ≤
      1024*(20*(B/A)^2/η)^3*(δ+e)^2 := by
  let u := (δ+e)^((3:ℝ)⁻¹)
  have hu : 0 < u := Real.rpow_pos_of_pos hs _
  have h3 : u^3 = δ+e := by simpa using Real.rpow_inv_natCast_pow hs.le (by decide : (3:ℕ) ≠ 0)
  have h1 : u ≤ 1 := by
    by_contra! h
    have : (1:ℝ)^3 < u^3 := pow_lt_pow_left₀ h (by norm_num) (by decide)
    linarith
  have hscale := uniform_scale (m := m) ht hd0 he hu h3.symm h1
  have upper := (joint_rates hg hh hA hab lo hi hm hmτ ht hsign hlimit he hv hd hd0 hη hηm
    (hmτ.trans ht)).2.2
  refine upper.trans ?_
  have hn : 0 ≤ scaleSq m τ δ e := by
    have hz := sub_nonneg.mpr hmτ
    have hq := sub_nonneg.mpr ht
    unfold scaleSq
    split_ifs <;> positivity
  calc
    _ ≤ 16*(20*(B/A)^2/η)^3*(4*u^2)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hscale 3) (by positivity)
    _ = _ := by rw [← h3]; ring

end Canc
