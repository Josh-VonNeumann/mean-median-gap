import Transport
import MongeRank
import PowerCost

/-!
# Transporting a dual pair from ranks to values

The rank potentials need no regularity assumption. The infima below
have open strict sublevel sets, and the diagonal identities recover
the original functions on the two ranges. Compactness bounds every
integrand on the support of every coupling.
-/
noncomputable section
open Set MeasureTheory Gram Canc Filter
namespace RankOT

private theorem ranks_mem : ∀ᵐ t ∂μ, t ∈ unit := by
  filter_upwards [show ∀ᵐ t ∂μ, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
    with t ht using ⟨ht.1.le,ht.2⟩

private theorem lift_one {Q R G F : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : ∀ y, Continuous fun x => c x y)
    (hn : ∀ x y, 0 ≤ c x y) {K : ℝ} (hk : ∀ t ∈ unit, G t ≤ K)
    (hi : ∀ u ∈ unit, ∀ v ∈ unit, F u + G v ≤ c (Q u) (R v))
    (he : ∀ t ∈ unit, F t + G t = c (Q t) (R t)) :
    ∃ f : ℝ → ℝ, Measurable f ∧ ∀ u ∈ unit, f (Q u) = F u := by
  let S := fun x => (fun v => c x (R v) - G v) '' unit
  have hb (x : ℝ) : BddBelow (S x) := by
    refine ⟨-K,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    dsimp
    linarith only [hn x (R v),hk v hv]
  have hs (x : ℝ) : (S x).Nonempty := ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩
  refine ⟨fun x => sInf (S x),measurable_of_Iio fun a => ?_,?_⟩
  · apply IsOpen.measurableSet
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    obtain ⟨_,⟨v,hv,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (hs x) (show sInf (S x) < a from hx)
    refine ⟨{z | c z (R v) - G v < a},?_,isOpen_lt ((hc (R v)).sub continuous_const)
      continuous_const,hlt⟩
    intro z hz
    exact lt_of_le_of_lt (csInf_le (hb z) ⟨v,hv,rfl⟩) hz
  · intro u hu
    refine le_antisymm (le_trans (csInf_le (hb _) ⟨u,hu,rfl⟩) ?_)
      (le_csInf (hs _) ?_)
    · dsimp
      linarith only [he u hu]
    · rintro _ ⟨v,hv,rfl⟩
      exact le_sub_iff_add_le.mpr (hi u hu v hv)

private theorem transfer_bound {π : Measure (ℝ × ℝ)} {p : ℝ × ℝ → ℝ} {Q : ℝ → ℝ}
    (hp : Measurable p) (hq : Measurable Q)
    (hm : π.map p = μ.map Q) {f : ℝ → ℝ} (hf : Measurable f)
    {K : ℝ} (hk : ∀ t ∈ unit, ‖f (Q t)‖ ≤ K) :
    Integrable (fun t => f (Q t)) μ ∧ Integrable (fun z => f (p z)) π ∧
    (∫ z, f (p z) ∂π) = ∫ x, f (Q x) ∂μ := by
  have hi : Integrable (f ∘ Q) μ :=
    (integrable_const K).mono' (hf.comp hq).aestronglyMeasurable (ranks_mem.mono hk)
  have hi' : Integrable f (μ.map Q) :=
    (integrable_map_measure hf.aestronglyMeasurable hq.aemeasurable).mpr hi
  rw [← hm] at hi'
  refine ⟨hi,(integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).mp hi',?_⟩
  rw [← integral_map hp.aemeasurable hf.aestronglyMeasurable,hm,
    integral_map hq.aemeasurable hf.aestronglyMeasurable]

private theorem in_image {π : Measure (ℝ × ℝ)} {p : ℝ × ℝ → ℝ} {Q : ℝ → ℝ}
    (hp : Measurable p) (hq : Measurable Q) (hc : ContinuousOn Q unit)
    (hm : π.map p = μ.map Q) : ∀ᵐ z ∂π, p z ∈ Q '' unit := by
  apply ae_of_ae_map (f := p) hp.aemeasurable
  rw [hm]
  apply (ae_map_iff (p := fun x => x ∈ Q '' unit) hq.aemeasurable
    (isCompact_Icc.image_of_continuousOn hc).measurableSet).mpr
  exact ranks_mem.mono fun t ht => ⟨t,ht,rfl⟩

def generalCosts (c : ℝ → ℝ → ℝ) (P R : Measure ℝ) : Set ℝ :=
  {v | ∃ π : Measure (ℝ × ℝ), π.fst = P ∧ π.snd = R ∧
    (∫ z, c z.1 z.2 ∂π) = v}

/-- Optimality for any continuous nonnegative Monge cost on the line. -/
theorem minimum_monge {Q R : ℝ → ℝ} {c : ℝ → ℝ → ℝ} (hm : Monge c)
    (hc : Continuous fun z : ℝ × ℝ => c z.1 z.2) (hn : ∀ x y, 0 ≤ c x y)
    (hq : Monotone Q) (hr : Monotone R)
    (hQ : ContinuousOn Q unit) (hR : ContinuousOn R unit) :
    IsLeast (generalCosts c (μ.map Q) (μ.map R)) (∫ t, c (Q t) (R t) ∂μ) := by
  constructor
  · refine ⟨μ.map (fun t => (Q t,R t)),Measure.fst_map_prodMk hr.measurable,
      Measure.snd_map_prodMk hq.measurable,?_⟩
    exact integral_map (hq.measurable.prodMk hr.measurable).aemeasurable hc.aestronglyMeasurable
  rintro _ ⟨π,hx,hy,rfl⟩
  obtain ⟨F,G,hi,he⟩ := monge_rank hq hr hm
  have hs := in_image measurable_fst hq.measurable hQ (π := π) hx
  have ht := in_image measurable_snd hr.measurable hR (π := π) hy
  obtain ⟨K,hK⟩ := ((isCompact_Icc.image_of_continuousOn hQ).prod
    (isCompact_Icc.image_of_continuousOn hR)).exists_bound_of_continuousOn hc.continuousOn
  have hmax (u) (hu : u ∈ unit) (v) (hv : v ∈ unit) : F u + G v ≤ K :=
    (hi u hu v hv).trans ((le_abs_self _).trans
      (hK (Q u, R v) ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩))
  have h0 : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
  obtain ⟨f,hf,ef⟩ := lift_one (Q := Q) (R := R) (c := c)
    (fun y => hc.comp (continuous_id'.prodMk (continuous_const (y := y)))) hn
    (K := K-F 0) (fun v hv => le_sub_iff_add_le'.mpr (hmax 0 h0 v hv)) hi he
  obtain ⟨g,hg,eg⟩ := lift_one (Q := R) (R := Q) (F := G) (G := F)
    (c := fun y x => c x y)
    (fun x => hc.comp ((continuous_const (y := x)).prodMk continuous_id')) (fun y x => hn x y)
    (K := K-G 0) (fun u hu => le_sub_iff_add_le.mpr (hmax u hu 0 h0))
    (fun v hv u hu => by rw [add_comm]; exact hi u hu v hv)
    (fun t h => by rw [add_comm]; exact he t h)
  obtain ⟨ifq,hfi,eqf⟩ := transfer_bound measurable_fst hq.measurable (π := π) hx hf
    (K := K + |F 0| + |G 0|) (by
      intro t ht
      rw [Real.norm_eq_abs,ef t ht,abs_le]
      constructor <;> linarith only [hmax 0 h0 t ht,hmax t ht 0 h0,hn (Q t) (R t),he t ht,
        le_abs_self (F 0), neg_le_abs (F 0),le_abs_self (G 0),neg_le_abs (G 0),abs_nonneg (F 0),
        abs_nonneg (G 0)])
  obtain ⟨igr,hgi,eqg⟩ := transfer_bound measurable_snd hr.measurable (π := π) hy hg
    (K := K + |F 0| + |G 0|) (by
      intro t ht
      rw [Real.norm_eq_abs,eg t ht,abs_le]
      constructor <;> linarith only [hmax 0 h0 t ht,hmax t ht 0 h0,hn (Q t) (R t),he t ht,
        le_abs_self (F 0), neg_le_abs (F 0),le_abs_self (G 0),neg_le_abs (G 0),abs_nonneg (F 0),
        abs_nonneg (G 0)])
  haveI : IsFiniteMeasure π := ⟨by
    rw [← Measure.fst_univ,hx]
    exact measure_lt_top _ _⟩
  have ic : Integrable (fun z : ℝ × ℝ => c z.1 z.2) π :=
    (integrable_const K).mono' hc.aestronglyMeasurable
      ((hs.and ht).mono fun z hz => hK z hz)
  calc
    _ = ∫ t, f (Q t) + g (R t) ∂μ := by
      refine integral_congr_ae (ranks_mem.mono fun t ht => ?_)
      change c (Q t) (R t) = f (Q t) + g (R t)
      rw [ef t ht,eg t ht,he t ht]
    _ = ∫ z, f z.1 + g z.2 ∂π := by rw [integral_add ifq igr,integral_add hfi hgi,eqf,eqg]
    _ ≤ _ := by
      refine integral_mono_ae (hfi.add hgi) ic ?_
      filter_upwards [hs,ht] with z hz hz'
      obtain ⟨u,hu,eu⟩ := hz
      obtain ⟨v,hv,ev⟩ := hz'
      change f z.1 + g z.2 ≤ c z.1 z.2
      rw [← eu,← ev,ef u hu,eg v hv]
      exact hi u hu v hv

/-- The same rank coupling attains all the finite power costs. -/
theorem minimum_power {g h : ℝ → ℝ} (hg : Integrable g μ) (hh : Integrable h μ)
    (hg' : ∀ᵐ t ∂μ, 0 ≤ g t) (hh' : ∀ᵐ t ∂μ, 0 ≤ h t) (p : ℝ) (hp : 1 ≤ p) :
    IsLeast (generalCosts (fun x y => |x-y|^p) (law g) (law h))
      (∫ t, |changeQ g t-changeQ h t|^p ∂μ) :=
  minimum_monge (c := fun x y => |x-y|^p) (power_monge hp)
    ((continuous_fst.sub continuous_snd).abs.rpow_const fun _ => Or.inr (zero_le_one.trans hp))
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (monotone_changeQ hg hg') (monotone_changeQ hh hh')
    (Insurance.continuous_primitive hg) (Insurance.continuous_primitive hh)

end RankOT
