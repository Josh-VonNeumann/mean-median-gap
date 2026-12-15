import CancBranch

/-!
# Variance premiums and an optimality certificate in reflected ranks

Here m is the reflected split, g the competitor and h the reference slope.
The primitive is centered. No lower slope bound is assumed. The proofs use
Lebesgue integrals, including the potential of h and the squared distance.
The loading β is an augmented loading, equal to the actual loading ℓ when
the variance ceiling does not contribute a multiplier.
-/

noncomputable section
open MeasureTheory Set Gram Filter Canc

namespace Insurance

variable {g h f : ℝ → ℝ} {m τ ℓ β γ : ℝ}

/-- Excess of the reflected rank objective. -/
def excess (m ℓ : ℝ) (g h : ℝ → ℝ) : ℝ :=
  deficit m g h + ℓ * (energy g - energy h)

/-- Integral of the squared difference of centered primitives. -/
def distSq (g h : ℝ → ℝ) : ℝ :=
  energy (fun s => g s - h s)

/-- First-order price of a slope change. -/
def first (m ℓ : ℝ) (g h : ℝ → ℝ) : ℝ :=
  ∫ t, (2*ℓ*pot h t - gapWeight m t) * (g t - h t) ∂μ

/-- The integral of the signed residual in the charged identity. -/
def residual (m γ : ℝ) (g h : ℝ → ℝ) : ℝ :=
  ∫ t, (pot h t - γ * gapWeight m t) * (g t - h t) ∂μ

/-- Competitor minus reference has the opposite sign on the active interval. -/
def Signs (m τ : ℝ) (g h : ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
    (m ≤ t → t ≤ τ → g t - h t ≤ 0)

private theorem on_unit : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

private theorem avoid (s : ℝ) : ∀ᵐ t ∂μ, t ≠ s := by rw [ae_iff]; simp

theorem distSq_nonneg (g h : ℝ → ℝ) : 0 ≤ distSq g h :=
  integral_nonneg fun _ => sq_nonneg _

theorem distSq_eq (hg : Integrable g μ) (hh : Integrable h μ) :
    distSq g h = ∫ x, (changeQ g x - changeQ h x)^2 ∂μ := by
  unfold distSq energy
  simp_rw [changeQ_sub hg hh]

private theorem pot_test (hh : Integrable h μ) (hf : Integrable f μ) :
    Integrable (fun t => pot h t * f t) μ := by
  let K := fun z : ℝ × ℝ => min z.1 z.2 - z.1 * z.2
  have hc : Continuous K :=
    (continuous_fst.min continuous_snd).sub (continuous_fst.mul continuous_snd)
  have hk : ∀ᵐ z ∂μ.prod μ, ‖K z‖ ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae on_unit,
      Measure.quasiMeasurePreserving_snd.ae on_unit] with z hz hw
    have hp := mul_nonneg hz.1.le hw.1.le
    have h0 : 0 ≤ K z :=
      sub_nonneg.mpr (le_min (mul_le_of_le_one_right hz.1.le hw.2)
        (mul_le_of_le_one_left hw.1.le hz.2))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact (sub_le_self _ hp).trans ((min_le_left _ _).trans hz.2)
  have hprod := ((hf.mul_prod hh).bdd_mul' hc.aestronglyMeasurable hk).integral_prod_left
  refine hprod.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [pot, ← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => by dsimp [K]; ring

private theorem variance_expansion (hg : Integrable g μ) (hh : Integrable h μ) :
    energy g - energy h =
      2 * (∫ t, pot h t * (g t - h t) ∂μ) + distSq g h := by
  have hf : Integrable (fun t => g t - h t) μ := hg.sub hh
  have hhf : Integrable (fun x => changeQ h x * changeQ (fun t => g t - h t) x) μ :=
    (integrable_changeQ hf).bdd_mul' (integrable_changeQ hh).aestronglyMeasurable
      (Eventually.of_forall (changeQ_bound hh))
  rw [pot_pairing hh hf, distSq, energy, energy, energy,
    ← integral_sub (integrable_changeQ_sq hg) (integrable_changeQ_sq hh),
    ← integral_const_mul, ← integral_add (hhf.const_mul _) (integrable_changeQ_sq hf)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp
  rw [changeQ_sub hg hh]
  ring

/-- Equation (6.2), both equalities, with an arbitrary scalar γ. -/
theorem charged (hg : Integrable g μ) (hh : Integrable h μ) (m ℓ γ : ℝ) :
    excess m ℓ g h = first m ℓ g h + ℓ * distSq g h ∧
    excess m ℓ g h = (1 - 2*ℓ*γ) * deficit m g h +
      ℓ * (distSq g h + 2 * residual m γ g h) := by
  have hf : Integrable (fun t => g t - h t) μ := hg.sub hh
  have ip := pot_test hh hf
  have ic := gap_integrable hf m
  unfold excess first residual deficit
  rw [variance_expansion hg hh]
  simp_rw [sub_mul, mul_assoc (2*ℓ) _ _, mul_assoc γ _ _]
  rw [integral_sub (ip.const_mul _) ic, integral_sub ip (ic.const_mul _),
    integral_const_mul, integral_const_mul]
  constructor <;> ring

theorem as_gap (f : ℝ → ℝ) (x : ℝ) :
    changeQ f x = -(∫ t, gapWeight x t * f t ∂μ) := by
  rw [changeQ, ← integral_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp [gapWeight]
  split <;> ring

/-- Primitive increment formula, valid for signed integrable slopes. -/
theorem increment (hf : Integrable f μ) {x y : ℝ} (hxy : x ≤ y) :
    changeQ f y - changeQ f x = ∫ t in Ioc x y, f t ∂μ := by
  rw [as_gap, as_gap, neg_sub_neg, ← integral_sub (gap_integrable hf x) (gap_integrable hf y),
    ← integral_indicator (μ := μ) (s := Ioc x y) measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [avoid x, avoid y] with t tx ty
  rw [gapWeight, gapWeight]
  rcases lt_or_gt_of_ne tx with hx | hx
  · rw [if_pos hx, if_pos (hx.trans_le hxy),
      indicator_of_not_mem (show t ∉ Ioc x y from fun ht => (not_lt.mpr hx.le) ht.1)]
    ring
  rw [if_neg (not_lt.mpr hx.le)]
  rcases lt_or_gt_of_ne ty with hy | hy
  · rw [if_pos hy, indicator_of_mem (show t ∈ Ioc x y from ⟨hx,hy.le⟩)]
    ring
  rw [if_neg (not_lt.mpr hy.le),
    indicator_of_not_mem (show t ∉ Ioc x y from fun ht => (not_le.mpr hy) ht.2)]
  ring

theorem continuous_primitive (hf : Integrable f μ) :
    ContinuousOn (changeQ f) (Icc (0:ℝ) 1) := by
  have hc := intervalIntegral.continuousOn_primitive
    (show IntegrableOn f (Icc (0:ℝ) 1) μ from hf.integrableOn)
  refine (hc.add (continuousOn_const (c := changeQ f 0))).congr ?_
  intro x hx
  change changeQ f x = (∫ t in Ioc (0:ℝ) x, f t ∂μ) + changeQ f 0
  rw [← increment hf hx.1, sub_add_cancel]

/-- For the three intervals in the switch problem a vanishing distance
already determines the slope up to a null set. -/
theorem slope_eq_of_zero (hg : Integrable g μ) (hh : Integrable h μ)
    (hm : 0 ≤ m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hs : Signs m τ g h) (hz : distSq g h = 0) : g =ᵐ[μ] h := by
  let f := fun t => g t - h t
  have hf : Integrable f μ := hg.sub hh
  have hsq := (integral_eq_zero_iff_of_nonneg
    (fun x => sq_nonneg _) (integrable_changeQ_sq hf)).mp hz
  have h₀ : changeQ f =ᵐ[μ] 0 := by
    filter_upwards [hsq] with x hx
    exact sq_eq_zero_iff.mp hx
  have hr : μ = volume.restrict (Icc (0:ℝ) 1) := Measure.restrict_congr_set Ioc_ae_eq_Icc
  rw [hr] at h₀
  have he := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h₀
    (continuous_primitive hf) continuousOn_const
  have cut (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      (∫ t in Ioc a b, f t ∂μ) = 0 := by
    rw [← increment hf hab, he ⟨ha.trans hab, hb⟩, he ⟨ha, hab.trans hb⟩]
    exact sub_self _
  have total := cut 0 1 le_rfl zero_le_one le_rfl
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero
    (on_unit.mono fun _ ht' hn => (hn ht').elim)] at total
  have heart := cut m τ hm hmτ ht
  have ha : (∫ t, |f t| ∂μ) = 0 := by
    calc
      _ = ∫ t, f t - 2 * (Ioc m τ).indicator f t ∂μ := by
        apply integral_congr_ae
        filter_upwards [hs, avoid m] with t hst hne
        by_cases hin : t ∈ Ioc m τ
        · rw [indicator_of_mem hin, abs_of_nonpos (show f t ≤ 0 from hst.2 hin.1.le hin.2)]
          ring
        · have hout : t < m ∨ τ < t := by
            rcases lt_or_gt_of_ne hne with htm|htm
            · exact Or.inl htm
            exact Or.inr (not_le.mp fun hle => hin ⟨htm,hle⟩)
          rw [indicator_of_not_mem hin, abs_of_nonneg (show 0 ≤ f t from hst.1 hout)]
          ring
      _ = 0 := by
        rw [integral_sub hf ((hf.indicator measurableSet_Ioc).const_mul _),
          integral_const_mul, integral_indicator measurableSet_Ioc, heart, total]
        ring
  have hz' := (integral_eq_zero_iff_of_nonneg (fun t => abs_nonneg (f t)) hf.abs).mp ha
  filter_upwards [hz'] with t ht'
  exact sub_eq_zero.mp (abs_eq_zero.mp ht')

/-- The divided potential at the switch, with the separate formula at one. -/
def gamma (h : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if τ < 1 then adj h τ else ∫ t, t * h t ∂μ

private theorem nonneg_pot (hn : ∀ᵐ t ∂μ, 0 ≤ h t)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ pot h x := by
  apply integral_nonneg_of_ae
  filter_upwards [on_unit, hn] with t ht hh
  exact mul_nonneg (sub_nonneg.mpr (le_min (mul_le_of_le_one_right hx.1 ht.2)
    (mul_le_of_le_one_left ht.1.le hx.2))) hh

theorem gamma_nonneg (hn : ∀ᵐ t ∂μ, 0 ≤ h t) (hτ : τ ∈ Icc (0:ℝ) 1) :
    0 ≤ gamma h τ := by
  unfold gamma
  split
  · exact div_nonneg (nonneg_pot hn hτ) (sub_nonneg.mpr hτ.2)
  apply integral_nonneg_of_ae
  filter_upwards [on_unit, hn] with s hs h'
  exact mul_nonneg hs.1.le h'

/-- The bound extends to rank one even for zero terminal slopes. -/
theorem gamma_mono (hh : Integrable h μ) (hn : ∀ᵐ t ∂μ, 0 ≤ h t)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    gamma h x ≤ gamma h y := by
  rcases (hxy.trans hy).eq_or_lt with h1|hx1
  · rw [le_antisymm hxy (hy.trans h1.ge)]
  rw [gamma, if_pos hx1, gamma]
  split
  · rename_i hy1
    have ha := adj_diff_le (S := fun _ => 2*(0:ℝ)) (integrable_const _) hh
      (by simpa using hn) (show x ∈ Ico (0:ℝ) 1 from ⟨hx,hx1⟩)
      ⟨hx.trans hxy,hy1⟩ hxy
    rw [adj_const 0 (show y ∈ Ico (0:ℝ) 1 from ⟨hx.trans hxy,hy1⟩),
      adj_const 0 (show x ∈ Ico (0:ℝ) 1 from ⟨hx,hx1⟩)] at ha
    linarith only [ha]
  rw [adj, div_le_iff₀ (sub_pos.mpr hx1), ← integral_mul_const]
  have ii : Integrable (fun t => t * h t) μ := by
    refine hh.bdd_mul' (f := fun t => t) (c := 1) measurable_id.aestronglyMeasurable ?_
    filter_upwards [on_unit] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1.le]
    exact hs.2
  refine integral_mono_ae (pot_integrable hh ⟨hx,hx1.le⟩) (ii.mul_const _) ?_
  filter_upwards [hn] with s hs
  change (min x s - x*s) * h s ≤ s * h s * (1-x)
  linarith only [mul_le_mul_of_nonneg_right (min_le_right x s) hs]

private theorem right_formula (h : ℝ → ℝ) {t : ℝ} (ht : t < 1) :
    pot h t = gamma h t * (1-t) := by
  rw [gamma, if_pos ht, adj, div_mul_cancel₀ _ (sub_pos.mpr ht).ne']

/-- Nonnegative residual of the divided potential after subtracting
its value at the switch. This includes a switch at the peak. -/
theorem residual_nonneg (hh : Integrable h μ) (hn : ∀ᵐ t ∂μ, 0 ≤ h t)
    (hm : 0 ≤ m) (hmτ : m ≤ τ) (hτ : τ ≤ 1) (hs : Signs m τ g h) :
    0 ≤ residual m (gamma h τ) g h := by
  apply integral_nonneg_of_ae
  filter_upwards [on_unit, hs, avoid 1] with t ht hst ht1
  have ht' := ht.2.lt_of_ne ht1
  have ht0 := ht.1.le
  change 0 ≤ (pot h t - gamma h τ * gapWeight m t) * (g t - h t)
  rw [gapWeight]
  split
  · rename_i htm
    rw [mul_neg, sub_neg_eq_add]
    exact mul_nonneg (add_nonneg (nonneg_pot hn ⟨ht0,ht.2⟩)
      (mul_nonneg (gamma_nonneg hn ⟨hm.trans hmτ, hτ⟩) ht0)) (hst.1 (Or.inl htm))
  rename_i htm
  rw [right_formula h ht', ← sub_mul]
  rcases le_or_gt t τ with htτ|htτ
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (gamma_mono hh hn ht0 htτ hτ))
        (sub_nonneg.mpr ht.2)) (hst.2 (not_lt.mp htm) htτ)
  exact mul_nonneg (mul_nonneg
    (sub_nonneg.mpr (gamma_mono hh hn (hm.trans hmτ) htτ.le ht.2))
    (sub_nonneg.mpr ht.2)) (hst.1 (Or.inr htτ))

/-- At an interior switch both inequalities apply. At the peak only
the upper one applies, and at the minimum only the lower one applies. -/
def Supports (m τ β : ℝ) (h : ℝ → ℝ) : Prop :=
  (m < τ → 2*β*gamma h τ ≤ 1) ∧ (τ < 1 → 1 ≤ 2*β*gamma h τ)

theorem first_nonneg (hh : Integrable h μ) (hn : ∀ᵐ t ∂μ, 0 ≤ h t)
    (hm : 0 ≤ m) (hmτ : m ≤ τ) (hτ : τ ≤ 1) (hs : Signs m τ g h)
    (hb : 0 ≤ β) (hc : Supports m τ β h) : 0 ≤ first m β g h := by
  apply integral_nonneg_of_ae
  filter_upwards [on_unit, hs, avoid 1, avoid m] with t ht hst ht1 htm
  have ht' := ht.2.lt_of_ne ht1
  change 0 ≤ (2*β*pot h t - gapWeight m t) * (g t - h t)
  rw [gapWeight]
  rcases lt_or_gt_of_ne htm with hl|hr
  · rw [if_pos hl, sub_neg_eq_add]
    exact mul_nonneg (add_nonneg (mul_nonneg (by positivity)
      (nonneg_pot hn ⟨ht.1.le,ht.2⟩)) ht.1.le) (hst.1 (Or.inl hl))
  rw [if_neg (not_lt.mpr hr.le), right_formula h ht', ← mul_assoc]
  have hq := sub_nonneg.mpr ht.2
  rcases le_or_gt t τ with htτ|htτ
  · have he := (mul_le_mul_of_nonneg_left (gamma_mono hh hn ht.1.le htτ hτ)
      (show 0 ≤ 2*β by positivity)).trans (hc.1 (hr.trans_le htτ))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_left hq he))
      (hst.2 hr.le htτ)
  have he := (hc.2 (htτ.trans ht')).trans
    (mul_le_mul_of_nonneg_left (gamma_mono hh hn (hm.trans hmτ) htτ.le ht.2)
      (show 0 ≤ 2*β by positivity))
  exact mul_nonneg (sub_nonneg.mpr (le_mul_of_one_le_left hq he)) (hst.1 (Or.inr htτ))

private theorem at_peak (hg : Integrable g μ) (hh : Integrable h μ)
    (hs : Signs m 1 g h) (hd : deficit m g h ≤ 0) : g =ᵐ[μ] h := by
  have hf : Integrable (fun t => g t - h t) μ := hg.sub hh
  have hn : 0 ≤ᵐ[μ] (fun t => -(gapWeight m t * (g t - h t))) := by
    filter_upwards [hs, on_unit] with t hst ht
    change 0 ≤ -(gapWeight m t * (g t - h t))
    rw [neg_nonneg, gapWeight]
    split
    · rename_i htm
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1.le) (hst.1 (Or.inl htm))
    rename_i htm
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (hst.2 (not_lt.mp htm) ht.2)
  have ho := integral_nonneg_of_ae hn
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (gap_integrable hf m).neg).mp
    (le_antisymm (by rw [integral_neg]; exact hd) ho)
  filter_upwards [hz, on_unit, avoid 1] with t ht hu ht1
  have hw : gapWeight m t ≠ 0 := by
    rw [gapWeight]
    split
    · exact neg_ne_zero.mpr hu.1.ne'
    exact (sub_pos.mpr (hu.2.lt_of_ne ht1)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp ht)).resolve_left hw)

/-- A supporting loading yields a stronger inequality than the usual
bound with ℓ in place of β. If β > ℓ, the competitor must satisfy the
binding variance ceiling. At equality the competitor agrees with the
reference whenever its excess cost vanishes, including β = ℓ = 0. -/
theorem certificate (hg : Integrable g μ) (hh : Integrable h μ)
    (hn : ∀ᵐ t ∂μ, 0 ≤ h t) (hm : 0 ≤ m) (hmτ : m ≤ τ) (hτ : τ ≤ 1)
    (hs : Signs m τ g h) (hl : 0 ≤ ℓ) (hb : ℓ ≤ β) (hc : Supports m τ β h)
    (hv : ℓ < β → energy g ≤ energy h) :
    β * distSq g h ≤ excess m ℓ g h ∧ (excess m ℓ g h ≤ 0 → g =ᵐ[μ] h) := by
  have hb0 := hl.trans hb
  have he : β * distSq g h ≤ excess m ℓ g h := by
    apply le_trans (b := excess m β g h)
    · rw [(charged hg hh m β 0).1]
      exact le_add_of_nonneg_left (first_nonneg hh hn hm hmτ hτ hs hb0 hc)
    rcases hb.eq_or_lt with heq|hlt
    · rw [heq]
    unfold excess
    exact add_le_add_left (mul_le_mul_of_nonpos_right hb (sub_nonpos.mpr (hv hlt))) _
  refine ⟨he, fun hε => ?_⟩
  rcases hb0.eq_or_lt with heq|hpos
  · have ht : τ = 1 := by
      apply le_antisymm hτ
      refine le_of_not_gt fun ht => ?_
      have hy := hc.2 ht
      rw [← heq, mul_zero, zero_mul] at hy
      exact not_le.mpr zero_lt_one hy
    have hl0 := le_antisymm (hb.trans heq.ge) hl
    rw [ht] at hs
    rw [excess, hl0, zero_mul, add_zero] at hε
    exact at_peak hg hh hs hε
  have hz := le_of_mul_le_mul_left
    ((he.trans hε).trans_eq (mul_zero β).symm) hpos
  exact slope_eq_of_zero hg hh hm hmτ hτ hs (le_antisymm hz (distSq_nonneg g h))

/-- At the minimum feasible variance nonnegative slopes are rigid.
This also covers the degenerate zero ceiling without a finite multiplier. -/
theorem minimum_ceiling (hg : Integrable g μ) (hh : Integrable h μ)
    (hn : ∀ᵐ t ∂μ, 0 ≤ h t) (hge : ∀ᵐ t ∂μ, h t ≤ g t)
    (hv : energy g ≤ energy h) : g =ᵐ[μ] h := by
  have hp : 0 ≤ ∫ t, pot h t * (g t - h t) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [on_unit,hge] with t ht ht'
    exact mul_nonneg (nonneg_pot hn ⟨ht.1.le,ht.2⟩) (sub_nonneg.mpr ht')
  have hzero : distSq g h = 0 := by
    linarith only [variance_expansion hg hh, distSq_nonneg g h, hv, hp]
  refine slope_eq_of_zero (m := 0) (τ := 0) hg hh le_rfl le_rfl zero_le_one ?_ hzero
  unfold Signs
  filter_upwards [hge,on_unit] with t ht hu
  exact ⟨fun _ => sub_nonneg.mpr ht, fun _ ht0 => (not_le.mpr hu.1 ht0).elim⟩

/-- A measurable slope arc in reflected coordinates. -/
def arc (a b : ℝ → ℝ) (m τ : ℝ) : ℝ → ℝ :=
  (Ioc m τ).piecewise b a

/-- For the actual arc, the sign pattern follows from the band.
The loading test is scalar, with no positive slope floor assumption. -/
theorem arc_certificate {a b : ℝ → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hn : ∀ᵐ t ∂μ, 0 ≤ a t) (hg : Integrable g μ)
    (band : ∀ᵐ t ∂μ, a t ≤ g t ∧ g t ≤ b t)
    (hm : 0 ≤ m) (hmτ : m ≤ τ) (hτ : τ ≤ 1)
    (hl : 0 ≤ ℓ) (hlb : ℓ ≤ β) (hc : Supports m τ β (arc a b m τ))
    (hv : ℓ < β → energy g ≤ energy (arc a b m τ)) :
    β * distSq g (arc a b m τ) ≤ excess m ℓ g (arc a b m τ) ∧
    (excess m ℓ g (arc a b m τ) ≤ 0 → g =ᵐ[μ] arc a b m τ) := by
  have ha' : Integrable (arc a b m τ) μ :=
    Integrable.piecewise measurableSet_Ioc hb.integrableOn ha.integrableOn
  have hp : ∀ᵐ t ∂μ, 0 ≤ arc a b m τ t := by
    filter_upwards [hn, band] with t ht hu
    by_cases h : t ∈ Ioc m τ
    · rw [arc, piecewise_eq_of_mem _ _ _ h]
      exact (ht.trans hu.1).trans hu.2
    rw [arc, piecewise_eq_of_not_mem _ _ _ h]
    exact ht
  refine certificate hg ha' hp hm hmτ hτ ?_ hl hlb hc hv
  unfold Signs
  filter_upwards [band, avoid m] with t ht hn'
  constructor
  · intro h
    have h' : t ∉ Ioc m τ := by
      intro hin
      rcases h with h|h
      · exact (not_lt.mpr hin.1.le) h
      exact (not_lt.mpr hin.2) h
    rw [arc, piecewise_eq_of_not_mem _ _ _ h']
    exact sub_nonneg.mpr ht.1
  · intro hm' ht'
    have h' : t ∈ Ioc m τ := ⟨hm'.lt_of_ne (Ne.symm hn'),ht'⟩
    rw [arc, piecewise_eq_of_mem _ _ _ h']
    exact sub_nonpos.mpr ht.2

end Insurance
