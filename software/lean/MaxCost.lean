import LawGap
import AllOrders

/-!
# Optimal transport with a bound on the largest displacement

A coupling with displacement at most D gives two inequalities between
the distribution functions. Applying the generalized quantile identity
at each positive rank bounds the displacement in the common-rank coupling.
The converse uses exactly that coupling. Flat parts of the quantiles
are permitted.
-/

noncomputable section
open MeasureTheory Set Gram Canc Filter

namespace RankOT

def maxBudgets (P R : Measure ℝ) : Set ℝ :=
  {D | 0 ≤ D ∧ ∃ π : Measure (ℝ × ℝ), π.fst = P ∧ π.snd = R ∧
      ∀ᵐ z ∂π, |z.1 - z.2| ≤ D}

def Winfty (P R : Measure ℝ) : ℝ := sInf (maxBudgets P R)

def rankBudgets (Q R : ℝ → ℝ) : Set ℝ :=
  {D | 0 ≤ D ∧ ∀ᵐ u ∂μ, |Q u - R u| ≤ D}

private theorem rank_seen : ∀ᵐ t ∂μ, t ∈ Ioc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

private theorem cdf_at_rank {Q : ℝ → ℝ} (hq : Monotone Q)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    u ≤ (μ.map Q).real (Iic (Q u)) := by
  have h : Ioc 0 u ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_right hu.2
  have hm : μ.real (Ioc 0 u) = u := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left h, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hu.1.le]
  rw [map_measureReal_apply hq.measurable measurableSet_Iic]
  exact hm.symm.le.trans (measureReal_mono (fun _ ht => hq ht.2))

private theorem rank_at_cdf {Q : ℝ → ℝ} (hq : Monotone Q)
    (hc : ContinuousOn Q unit) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    {y : ℝ} (hy : u ≤ (μ.map Q).real (Iic y)) : Q u ≤ y := by
  have hb : BddBelow {z | u ≤ (μ.map Q).real (Iic z)} := by
    refine ⟨Q 0, ?_⟩
    intro z hz
    change u ≤ (μ.map Q).real (Iic z) at hz
    by_contra! hlt
    have empty : (Q ⁻¹' Iic z) ∩ Ioc 0 1 = ∅ := by
      refine Set.Subset.antisymm ?_ (empty_subset _)
      intro t ht
      exact (not_lt.mpr ((hq ht.2.1.le).trans ht.1) hlt).elim
    rw [measureReal_def, Measure.map_apply hq.measurable measurableSet_Iic,
      Measure.restrict_apply (hq.measurable measurableSet_Iic), empty, measure_empty,
      ENNReal.toReal_zero] at hz
    exact (not_le.mpr hu.1) hz
  rw [← quantile_map hq hc hu.1 hu.2]
  exact csInf_le hb hy

private theorem shift_cdf {π : Measure (ℝ × ℝ)} {p q : ℝ × ℝ → ℝ}
    (hp : Measurable p) (hq : Measurable q) {D : ℝ}
    (hb : ∀ᵐ z ∂π, p z ≤ q z + D) [IsFiniteMeasure (π.map p)] (x : ℝ) :
    (π.map q).real (Iic x) ≤ (π.map p).real (Iic (x+D)) := by
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [Measure.map_apply hq measurableSet_Iic, Measure.map_apply hp measurableSet_Iic]
  apply measure_mono_ae
  filter_upwards [hb] with z hz
  intro hx
  exact hz.trans (add_le_add_right (show q z ≤ x from hx) D)

variable {g h : ℝ → ℝ} {D : ℝ}

theorem max_displacement (hg : Integrable g μ) (hh : Integrable h μ)
    (hp : ∀ᵐ t ∂μ, 0 ≤ g t) (hp' : ∀ᵐ t ∂μ, 0 ≤ h t)
    {π : Measure (ℝ × ℝ)} (hf : π.fst = law g) (hs : π.snd = law h)
    (hb : ∀ᵐ z ∂π, |z.1 - z.2| ≤ D) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    |changeQ g u - changeQ h u| ≤ D := by
  have hmg := monotone_changeQ hg hp
  have hmh := monotone_changeQ hh hp'
  change π.map Prod.fst = law g at hf
  change π.map Prod.snd = law h at hs
  letI : IsProbabilityMeasure (π.map Prod.fst) := hf.symm ▸ law_probability hg hp
  letI : IsProbabilityMeasure (π.map Prod.snd) := hs.symm ▸ law_probability hh hp'
  have h1 := shift_cdf measurable_fst measurable_snd
    (hb.mono (fun z hz => show z.1 ≤ z.2 + D by linarith only [(abs_le.mp hz).2]))
    (changeQ h u)
  have h2 := shift_cdf measurable_snd measurable_fst
    (hb.mono (fun z hz => show z.2 ≤ z.1 + D by linarith only [(abs_le.mp hz).1]))
    (changeQ g u)
  rw [hf,hs] at h1 h2
  have h3 := rank_at_cdf hmg (Insurance.continuous_primitive hg) hu
    ((cdf_at_rank hmh hu).trans h1)
  have h4 := rank_at_cdf hmh (Insurance.continuous_primitive hh) hu
    ((cdf_at_rank hmg hu).trans h2)
  rw [abs_le]
  constructor <;> linarith only [h3,h4]

theorem max_coupling_iff (hg : Integrable g μ) (hh : Integrable h μ)
    (hp : ∀ᵐ t ∂μ, 0 ≤ g t) (hp' : ∀ᵐ t ∂μ, 0 ≤ h t) :
    (∃ π : Measure (ℝ × ℝ), π.fst = law g ∧ π.snd = law h ∧
      ∀ᵐ z ∂π, |z.1 - z.2| ≤ D) ↔
    ∀ᵐ u ∂μ, |changeQ g u - changeQ h u| ≤ D := by
  constructor
  · rintro ⟨π,hf,hs,hb⟩
    exact rank_seen.mono fun _ hu => max_displacement hg hh hp hp' hf hs hb hu
  · intro hb
    have hq := (monotone_changeQ hg hp).measurable
    have hr := (monotone_changeQ hh hp').measurable
    refine ⟨μ.map (fun t => (changeQ g t,changeQ h t)),Measure.fst_map_prodMk hr,
      Measure.snd_map_prodMk hq,?_⟩
    exact (ae_map_iff (p := fun z : ℝ × ℝ => |z.1 - z.2| ≤ D)
      (hq.prodMk hr).aemeasurable
      (measurableSet_le (continuous_fst.sub continuous_snd).abs.measurable measurable_const)).mpr hb

theorem max_transport_identity (hg : Integrable g μ) (hh : Integrable h μ)
    (hp : ∀ᵐ t ∂μ, 0 ≤ g t) (hp' : ∀ᵐ t ∂μ, 0 ≤ h t) :
    Winfty (law g) (law h) = sInf (rankBudgets (changeQ g) (changeQ h)) := by
  have he : maxBudgets (law g) (law h) = rankBudgets (changeQ g) (changeQ h) := by
    ext d
    exact and_congr_right fun _ => max_coupling_iff hg hh hp hp'
  rw [Winfty,he]


/-- The budget is attained at the supremum of the pointwise displacements
over positive ranks. In particular all the infima above are nonempty. -/
theorem max_attainment (hg : Integrable g μ) (hh : Integrable h μ)
    (hp : ∀ᵐ t ∂μ, 0 ≤ g t) (hp' : ∀ᵐ t ∂μ, 0 ≤ h t) :
    IsLeast (maxBudgets (law g) (law h))
      (sSup ((fun x => |changeQ g x - changeQ h x|) '' Ioc (0:ℝ) 1)) := by
  let S := (fun x => |changeQ g x - changeQ h x|) '' Ioc (0:ℝ) 1
  have hm : |changeQ g 1 - changeQ h 1| ∈ S := ⟨1, ⟨zero_lt_one,le_rfl⟩,rfl⟩
  have hb : BddAbove S := by
    refine ⟨∫ t, |g t - h t| ∂μ, ?_⟩
    rintro _ ⟨x,_,rfl⟩
    have hc := changeQ_bound (show Integrable (fun t => g t - h t) μ from hg.sub hh) x
    rw [Real.norm_eq_abs, changeQ_sub hg hh] at hc
    exact hc
  refine ⟨⟨(abs_nonneg _).trans (le_csSup hb hm),
    (max_coupling_iff hg hh hp hp').mpr ?_⟩, ?_⟩
  · exact rank_seen.mono fun t ht => le_csSup hb ⟨t,ht,rfl⟩
  · rintro D ⟨_,π,hf,hs,hb'⟩
    apply csSup_le ⟨_,hm⟩
    rintro _ ⟨x,hx,rfl⟩
    exact max_displacement hg hh hp hp' hf hs hb' hx

theorem max_upper (hg : Integrable g μ) (hh : Integrable h μ)
    (hp : ∀ᵐ t ∂μ, 0 ≤ g t) (hp' : ∀ᵐ t ∂μ, 0 ≤ h t)
    {K L : ℝ} (hu : OrdersUpper (fun x => changeQ g x - changeQ h x) K L) :
    Winfty (law g) (law h) ≤ K * L := by
  have h := max_attainment hg hh hp hp'
  rw [Winfty, h.csInf_eq]
  exact h.2 ⟨(abs_nonneg _).trans (hu.1 1),
    (max_coupling_iff hg hh hp hp').mpr (Eventually.of_forall hu.1)⟩

theorem max_lower (hg : Integrable g μ) (hh : Integrable h μ)
    (hp : ∀ᵐ t ∂μ, 0 ≤ g t) (hp' : ∀ᵐ t ∂μ, 0 ≤ h t)
    {ρ L : ℝ} (hl : OrdersLower (fun x => changeQ g x - changeQ h x) ρ L) :
    ρ * L ≤ Winfty (law g) (law h) := by
  have h := max_attainment hg hh hp hp'
  rw [Winfty, h.csInf_eq]
  exact hl.1 _ h.1.1 ((max_coupling_iff hg hh hp hp').mp h.1.2)

end RankOT
