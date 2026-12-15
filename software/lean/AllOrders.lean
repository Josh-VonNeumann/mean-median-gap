import LowerScale
import CancCeiling

/-!
# Simultaneous real orders and the essential supremum

All finite orders are quantified over real numbers p ≥ 1. Results
use integrals on the rank space and do not introduce a coupling.
For the infinite order a pointwise upper bound is paired with a lower
bound on any almost-everywhere majorant.
-/

noncomputable section
open Set MeasureTheory Gram Filter

namespace Canc

private theorem power_bound {z D p : ℝ} (hz : |z| ≤ D) (hp : 1 ≤ p) :
    |z|^p ≤ D^(p-1) * |z| := by
  have h : |z|^p = |z|^(p-1) * |z| := by
    simpa only [sub_add_cancel,Real.rpow_one] using
      (Real.rpow_add_of_nonneg (abs_nonneg z) (sub_nonneg.mpr hp) zero_le_one)
  rw [h]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg z)
    hz (sub_nonneg.mpr hp)) (abs_nonneg z)

private theorem integrate_order {Z : ℝ → ℝ} {D p : ℝ} (hi : Integrable Z μ)
    (hd : ∀ x, |Z x| ≤ D) (hp : 1 ≤ p) :
    Integrable (fun x => |Z x|^p) μ ∧
    (∫ x, |Z x|^p ∂μ) ≤ D^(p-1) * ∫ x, |Z x| ∂μ := by
  have hm : AEStronglyMeasurable (fun x => |Z x|^p) μ :=
    (hi.abs.aemeasurable.pow_const p).aestronglyMeasurable
  have hu := hi.abs.const_mul (D^(p-1))
  have hv : Integrable (fun x => |Z x|^p) μ := by
    refine hu.mono' hm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact power_bound (hd x) hp
  refine ⟨hv,?_⟩
  rw [← integral_const_mul]
  exact integral_mono hv hu (fun x => power_bound (hd x) hp)

private theorem take_root {K L p : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hp : 1 ≤ p) :
    ((K*L)^p * L)^(p⁻¹) = K * L^((1:ℝ) + p⁻¹) := by
  have hp' := zero_lt_one.trans_le hp
  rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hK hL) _) hL,
    Real.rpow_rpow_inv (mul_nonneg hK hL) hp'.ne',
    Real.rpow_add_of_nonneg hL zero_le_one (inv_nonneg.mpr hp'.le),Real.rpow_one,mul_assoc]

/-- A common constant works for every order, including p = 1 and L = 0. -/
theorem interpolate_orders {Z : ℝ → ℝ} {K L : ℝ} (hi : Integrable Z μ)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hz : ∀ x, |Z x| ≤ K*L)
    (h₁ : (∫ x, |Z x| ∂μ) ≤ K*L^2) (p : ℝ) (hp : 1 ≤ p) :
    Integrable (fun x => |Z x|^p) μ ∧
    (∫ x, |Z x|^p ∂μ) ≤ (K*L)^p * L ∧
    (∫ x, |Z x|^p ∂μ)^(p⁻¹) ≤ K * L^((1:ℝ)+p⁻¹) := by
  obtain ⟨hint,hu⟩ := integrate_order hi hz hp
  have h : (∫ x, |Z x|^p ∂μ) ≤ (K*L)^p * L := by
    calc
      _ ≤ (K*L)^(p-1) * (K*L^2) :=
        hu.trans (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg (mul_nonneg hK hL) _))
      _ = ((K*L)^(p-1) * (K*L)) * L := by ring
      _ = _ := by
        have hpow : (K*L)^(p-1)*(K*L) = (K*L)^p := by
          simpa only [sub_add_cancel,Real.rpow_one] using
            (Real.rpow_add_of_nonneg (mul_nonneg hK hL) (sub_nonneg.mpr hp) zero_le_one).symm
        rw [hpow]
  refine ⟨hint,h,?_⟩
  rw [← take_root hK hL hp]
  exact Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
    h (inv_nonneg.mpr (zero_le_one.trans hp))

/-- Simultaneous pointwise and integral upper bounds in rank coordinates. -/
def OrdersUpper (Z : ℝ → ℝ) (K L : ℝ) : Prop :=
  (∀ x, |Z x| ≤ K*L) ∧ ∀ p : ℝ, 1 ≤ p →
    Integrable (fun x => |Z x|^p) μ ∧
    (∫ x, |Z x|^p ∂μ) ≤ (K*L)^p * L ∧
    (∫ x, |Z x|^p ∂μ)^(p⁻¹) ≤ K * L^((1:ℝ)+p⁻¹)

theorem mass_to_orders {g h : ℝ → ℝ} {C T : ℝ} (hg : Integrable g μ)
    (hh : Integrable h μ) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hm : (∫ t, |g t - h t| ∂μ)^2 ≤ 16*C*T)
    (hi : (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤ C*T) :
    OrdersUpper (fun x => changeQ g x - changeQ h x)
      (C+4*Real.sqrt C) (Real.sqrt T) := by
  have h0 := Real.sqrt_nonneg T
  have hslope : (∫ t, |g t - h t| ∂μ) ≤ 4*Real.sqrt C*Real.sqrt T := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hC,Real.sq_sqrt hT]
    linarith only [hm]
  have hpoint (x : ℝ) : |changeQ g x - changeQ h x| ≤ (C+4*Real.sqrt C)*Real.sqrt T := by
    rw [← changeQ_sub hg hh, ← Real.norm_eq_abs]
    exact ((changeQ_bound (hg.sub' hh) x).trans hslope).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) h0)
  refine ⟨hpoint,interpolate_orders ((integrable_changeQ hg).sub' (integrable_changeQ hh))
    (by positivity) h0 hpoint ?_⟩
  rw [Real.sq_sqrt hT]
  exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hT)

private theorem order_scale_nonneg {m τ δ e : ℝ} (h : m ≤ τ) (ht : τ ≤ 1)
    (hd : 0 ≤ δ) (he : 0 ≤ e) : 0 ≤ scaleSq m τ δ e := by
  have hz := sub_nonneg.mpr h
  have hq := sub_nonneg.mpr ht
  unfold scaleSq
  dsimp only
  split_ifs <;> positivity

/-- All finite real orders and the pointwise bound under both tolerances. -/
theorem joint_orders {g h : ℝ → ℝ} {A B m τ e δ η : ℝ}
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
    OrdersUpper (fun x => changeQ g x - changeQ h x) (C+4*Real.sqrt C) (Real.sqrt L₂) := by
  intro C L₂
  have hB := hA.trans_le hab
  have hu := joint_rates hg hh hA hab lo hi hm hmτ ht hsign hlimit he hv hd hd0 hη hηm hm1
  exact mass_to_orders hg hh (by unfold C; positivity)
    (order_scale_nonneg hmτ ht hd0 he) hu.1 hu.2.1

/-- The same orders for centered primitives under a variance ceiling. -/
theorem ceiling_orders {g h : ℝ → ℝ} {A B m τ δ η : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |g t - h t| ≤ 1)
    (hceil : τ < 1 → energy g ≤ energy h) (hd : deficit m g h ≤ δ)
    (hd0 : 0 ≤ δ) (hdm : δ ≤ 1-m) (hη : 0 < η) (hηm : η ≤ m) :
    let C := 20*(B/A)^2/η * (1+B/A)
    let L₂ := scaleSq m τ δ 0
    OrdersUpper (fun x => changeQ g x - changeQ h x) (C+4*Real.sqrt C) (Real.sqrt L₂) := by
  intro C L₂
  have hB := hA.trans_le hab
  have hu := ceiling_rates hg hh hA hab lo hi hm hmτ ht hsign hlimit hceil hd hd0 hdm hη hηm
  exact mass_to_orders hg hh (by unfold C; positivity)
    (order_scale_nonneg hmτ ht hd0 le_rfl) hu.1 hu.2.1

/-- Simultaneous lower bounds from a pointwise estimate on a rank interval.
The first assertion tests all nonnegative essential upper bounds. -/
def OrdersLower (Z : ℝ → ℝ) (ρ L : ℝ) : Prop :=
  (∀ D : ℝ, 0 ≤ D → (∀ᵐ x ∂μ, |Z x| ≤ D) → ρ*L ≤ D) ∧
  ∀ p : ℝ, 1 ≤ p → Integrable (fun x => |Z x|^p) μ ∧
    (ρ*L)^p * L ≤ (∫ x, |Z x|^p ∂μ) ∧
    ρ * L^((1:ℝ)+p⁻¹) ≤ (∫ x, |Z x|^p ∂μ)^(p⁻¹)

private theorem orders_on_interval {f : ℝ → ℝ} {a b L ρ : ℝ}
    (hf : Integrable f μ) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hb : b ≤ 1) (hlen : L ≤ b-a) (hbig : ∀ x ∈ Ioc a b, ρ*L ≤ |changeQ f x|) :
    OrdersLower (changeQ f) ρ L := by
  constructor
  · intro D hD hbound
    by_contra! hbad
    have hpos : 0 < L := by
      by_contra! h
      exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hρ h).trans hD)) hbad
    have hab := hpos.trans_le hlen
    have hzero : μ (Ioc a b) = 0 := by
      apply measure_mono_null _ (ae_iff.mp hbound)
      intro x hx
      exact not_le_of_gt (hbad.trans_le (hbig x hx))
    rw [μ, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc ha hb),Real.volume_Ioc] at hzero
    exact (ENNReal.ofReal_pos.mpr hab).ne' hzero
  · intro p hp
    have hbig' (x) (hx : x ∈ Ioc a b) : (ρ*L)^p ≤ |changeQ f x|^p :=
      Real.rpow_le_rpow (mul_nonneg hρ hL) (hbig x hx) (zero_le_one.trans hp)
    have hpoint (x : ℝ) : |changeQ f x| ≤ ∫ t, |f t| ∂μ := by
      rw [← Real.norm_eq_abs]
      exact changeQ_bound hf x
    have hi := (integrate_order (integrable_changeQ hf) hpoint hp).1
    have h : (ρ*L)^p * L ≤ (∫ x, |changeQ f x|^p ∂μ) := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hlen (Real.rpow_nonneg (mul_nonneg hρ hL) p)).trans
        (window_floor hi ha (sub_nonneg.mp (hL.trans hlen)) hb
          (fun _ => Real.rpow_nonneg (abs_nonneg _) _) hbig')
    refine ⟨hi,h,?_⟩
    rw [← take_root hρ hL hp]
    exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (mul_nonneg hρ hL) _) hL)
      h (inv_nonneg.mpr (zero_le_one.trans hp))

/-- The same witness yields all orders. The interval certifies the
essential supremum lower bound whenever the scale is positive. -/
theorem Window.all_orders {S : Set (ℝ → ℝ)} {ρ T : ℝ}
    (hw : Window S ρ T) (hρ : 0 ≤ ρ) :
    ∃ f ∈ S, Integrable f μ ∧ OrdersLower (changeQ f) ρ (Real.sqrt T / 4) ∧
      ∃ u v : ℝ, 0 ≤ u ∧ v ≤ 1 ∧ Real.sqrt T / 4 ≤ v-u ∧
        ∀ x ∈ Ioc u v, ρ*(Real.sqrt T / 4) ≤ |changeQ f x| := by
  obtain ⟨f,hf,hi,a,b,c,ha,hab,hb,hc,ht,hconst⟩ := hw
  have hlen := sub_nonneg.mpr hab
  have hdiff (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      |changeQ f y - changeQ f x| = (y-x)*|c| := by
    rw [window_increment hi ha hb hconst hx hxy hy, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
  obtain ⟨u,v,hu,_,hv,hsize,hbig⟩ := window_quarter hab (abs_nonneg c) hdiff
  have hT := (Real.sqrt_le_left hlen).mpr ht
  have hgap : Real.sqrt T / 4 ≤ v-u := by linarith only [hT,hsize]
  have hbig' (x : ℝ) (hx : x ∈ Ioc u v) : ρ*(Real.sqrt T / 4) ≤ |changeQ f x| := by
    refine le_trans ?_ (hbig x hx)
    linarith only [mul_le_mul hT hc hρ hlen]
  have hu' := ha.trans hu
  have hv' := hv.trans hb
  exact ⟨f,hf,hi,orders_on_interval hi hρ (by positivity) hu' hv' hgap hbig',
    u,v,hu',hv',hgap,hbig'⟩

end Canc
