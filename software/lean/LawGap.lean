import Transport
import SharpBand

/-!
# From slope competitors to an optimization problem on probability laws

The class is the image of the normalized slope band under the centered
primitive. The quantile is the generalized inverse of the CDF. Each trial
records the square of the minimum quadratic cost over Borel couplings.
-/
noncomputable section
open MeasureTheory Set Gram Canc Canc.Band
namespace RankOT

def quantile (P : Measure ℝ) (m : ℝ) : ℝ :=
  sInf {x | m ≤ P.real (Iic x)}

def gap (P : Measure ℝ) (m : ℝ) : ℝ :=
  (∫ x, x ∂P) - quantile P m

def second (P : Measure ℝ) : ℝ := ∫ x, x^2 ∂P

def family (a b : ℝ → ℝ) : Set (Measure ℝ) :=
  {P | ∃ g, Fits a b g ∧ P = law g}

def maximizer (a b : ℝ → ℝ) (m v : ℝ) (P : Measure ℝ) : Prop :=
  P ∈ family a b ∧ second P = v ∧
    ∀ R ∈ family a b, second R = v → gap R m ≤ gap P m

def lawTrials (a b : ℝ → ℝ) (m v A δ e : ℝ) : Set ℝ :=
  {x | ∃ P R, maximizer a b m v P ∧ R ∈ family a b ∧ gap P m - gap R m ≤ δ ∧
    |second R - v| ≤ A*e ∧ x = W2sq R P ^ 2}

def allLawTrials (a b : ℝ → ℝ) (m A δ e : ℝ) : Set ℝ :=
  {x | ∃ v, x ∈ lawTrials a b m v A δ e}

variable {Q : ℝ → ℝ} {m : ℝ}

private theorem rank_mass {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    μ.real (Ioc 0 s) = s := by
  have h : Ioc 0 s ⊆ Ioc (0 : ℝ) 1 := fun _ hx => ⟨hx.1,hx.2.trans hs'⟩
  rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left h,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hs]

/-- The inverse-CDF identity also allows flat intervals. -/
theorem quantile_map (hq : Monotone Q) (hc : ContinuousOn Q (Icc 0 1))
    (hm : 0 < m) (hm1 : m ≤ 1) :
    quantile (μ.map Q) m = Q m := by
  have cdf (x : ℝ) : (μ.map Q).real (Iic x) = μ.real (Q ⁻¹' Iic x) := by
    rw [measureReal_def,Measure.map_apply hq.measurable measurableSet_Iic,measureReal_def]
  have mem : m ≤ (μ.map Q).real (Iic (Q m)) := by
    rw [cdf]
    exact (rank_mass hm.le hm1).symm.le.trans (measureReal_mono
      (fun _ hx => show Q _ ≤ Q m from hq hx.2))
  have low (y : ℝ) (hy : m ≤ (μ.map Q).real (Iic y)) : Q m ≤ y := by
    by_contra! hy'
    have aux : ∃ t ∈ Ico 0 m, y < Q t := by
      rcases lt_or_ge y (Q 0) with h|h
      · exact ⟨0,⟨le_rfl,hm⟩,h⟩
      have hi : (y+Q m)/2 ∈ Icc (Q 0) (Q m) := ⟨by linarith,by linarith⟩
      obtain ⟨t, ht, eq⟩ := intermediate_value_Icc hm.le
        (hc.mono (Icc_subset_Icc le_rfl hm1)) hi
      exact ⟨t,⟨ht.1,ht.2.lt_of_ne (by intro e; rw [e] at eq; linarith)⟩,by linarith⟩
    obtain ⟨t,ht,hyt⟩ := aux
    have sb : (Q ⁻¹' Iic y) ∩ Ioc 0 1 ⊆ Ioc (0:ℝ) t := by
      intro u hu
      have hqy : Q u ≤ y := hu.1
      exact ⟨hu.2.1,le_of_not_ge fun h => (not_lt_of_ge (hq h)) (hqy.trans_lt hyt)⟩
    rw [cdf,measureReal_def,Measure.restrict_apply (hq.measurable measurableSet_Iic)] at hy
    have rel : volume.real (Ioc (0:ℝ) t) = t := by
      rw [measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal ht.1]
    exact (not_le.mpr ht.2) (hy.trans ((measureReal_mono sb (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).trans rel.le))
  exact (show IsLeast {x | m ≤ (μ.map Q).real (Iic x)} (Q m) from ⟨mem,low⟩).csInf_eq

variable {a b g h : ℝ → ℝ} {A B v δ e : ℝ}

theorem nonneg (H : Bounds a b A B) (hg : Fits a b g) : ∀ᵐ t ∂μ, 0 ≤ g t := by
  filter_upwards [H.band,hg.2] with t ht hx
  exact H.pos.le.trans (ht.1.trans hx.1)

theorem gap_identity (H : Bounds a b A B) (hg : Fits a b g)
    (hm : 0 < m) (hm1 : m ≤ 1) : gap (law g) m = score m g := by
  have hp := nonneg H hg
  rw [gap,law_centered hg.1 hp,law,quantile_map (monotone_changeQ hg.1 hp)
    (Insurance.continuous_primitive hg.1) hm hm1,Insurance.as_gap,zero_sub, neg_neg]
  rfl

theorem second_eq (H : Bounds a b A B) (hg : Fits a b g) :
    second (law g) = energy g := law_second hg.1 (nonneg H hg)

theorem best_iff (H : Bounds a b A B) (hm : 0 < m) (hm1 : m < 1) (hh : Fits a b h) :
    maximizer a b m v (law h) ↔ BestAt a b m v h := by
  have eq := gap_identity H hh hm hm1.le
  constructor
  · rintro ⟨_,hv,hmx⟩
    rw [second_eq H hh] at hv
    obtain ⟨hl,hu⟩ := (feasible_energy H hm hm1 v).mp ⟨h,hh,hv⟩
    obtain ⟨k,hk⟩ : ∃ k, BestAt a b m v k := by
      rcases best_exists H hm hm1 hl hu with ⟨t,_,ht⟩|⟨t,_,ht⟩ <;> exact ⟨_,ht⟩
    have dom (f) (hf : Fits a b f) (hev : energy f = v) : score m f ≤ score m h := by
      have l := hmx (law f) ⟨f,hf,rfl⟩ ((second_eq H hf).trans hev)
      rwa [gap_identity H hf hm hm1.le,eq] at l
    have matchh := (hk.2.2 h hh hv).2 (dom k hk.1 hk.2.1)
    refine ⟨hh,hv,fun f hf hev => ⟨dom f hf hev,fun le => ?_⟩⟩
    exact ((hk.2.2 f hf hev).2 ((dom k hk.1 hk.2.1).trans le)).trans matchh.symm
  · intro hb
    refine ⟨⟨h,hh,rfl⟩,(second_eq H hh).trans hb.2.1,?_⟩
    rintro _ ⟨g,hg,rfl⟩ he
    rw [second_eq H hg] at he
    rw [eq,gap_identity H hg hm hm1.le]
    exact (hb.2.2 g hg he).1

theorem unique_law (H : Bounds a b A B) (hm : 0 < m) (hm1 : m < 1)
    (hl : energy a ≤ v) (hu : v ≤ energy b) :
    ∃! P, maximizer a b m v P := by
  obtain ⟨k,hk⟩ : ∃ k, BestAt a b m v k := by
    rcases best_exists H hm hm1 hl hu with ⟨t,_,ht⟩|⟨t,_,ht⟩ <;> exact ⟨_,ht⟩
  refine ⟨law k,(best_iff H hm hm1 hk.1).mpr hk,?_⟩
  intro P hP
  obtain ⟨h,hh,rfl⟩ := hP.1
  have heq := best_unique hk ((best_iff H hm hm1 hh).mp hP)
  have eq : changeQ h = changeQ k := by
    funext x
    unfold changeQ
    apply integral_congr_ae
    filter_upwards [heq] with t ht using by rw [ht]
  rw [law,law,eq]

theorem trials_eq (H : Bounds a b A B) (hm : 0 < m) (hm1 : m < 1) :
    lawTrials a b m v A δ e = trials a b m v A δ e := by
  ext x
  constructor
  · rintro ⟨P,_,hP,⟨g,hg,rfl⟩,hd,he,hx⟩
    obtain ⟨h,hh,rfl⟩ := hP.1
    rw [gap_identity H hh hm hm1.le, gap_identity H hg hm hm1.le] at hd
    rw [second_eq H hg] at he
    rw [fourth_identity H hg hh] at hx
    exact ⟨h,g,(best_iff H hm hm1 hh).mp hP,hg,hd,he,hx⟩
  · rintro ⟨h,g,hh,hg,hd,he,hx⟩
    refine ⟨law h,law g,(best_iff H hm hm1 hh.1).mpr hh,⟨g,hg,rfl⟩,?_,?_,?_⟩
    · rwa [gap_identity H hh.1 hm hm1.le, gap_identity H hg hm hm1.le]
    · rwa [second_eq H hg]
    · rwa [fourth_identity H hg hh.1]

theorem all_trials_eq (H : Bounds a b A B) (hm : 0 < m) (hm1 : m < 1) :
    allLawTrials a b m A δ e = allTrials a b m A δ e := by
  ext x
  simp only [allLawTrials,allTrials,mem_setOf_eq,trials_eq H hm hm1]

theorem uniform_law {η R : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ → ℝ} {m ρ A B δ e u : ℝ},
      Bounds a b A B → R*B ≤ A → 0 < ρ → ρ ≤ 1 → (∀ᵐ t ∂μ, ρ ≤ b t - a t) →
      η ≤ m → m ≤ 1-η → 0 ≤ δ → δ ≤ η^2/4 → 0 ≤ e → e ≤ η^2/4 →
      0 < u → δ+e = u^3 → u + u^2 ≤ 1-m →
      ρ^4*c^3/4096 * (δ+e)^2 ≤ sSup (allLawTrials a b m A δ e) ∧
      sSup (allLawTrials a b m A δ e) ≤ 1024*(20*(B/A)^2/η)^3*(δ+e)^2 := by
  obtain ⟨c,hc,hu⟩ := sharp_uniform hη hη' hR
  refine ⟨c,hc,?_⟩
  intro a b m ρ A B δ e u H hr hw hw' hgap hm hm1 hd hd' he he' hp heq hfit
  rw [all_trials_eq H (hη.trans_le hm) (by linarith)]
  exact hu H hr hw hw' hgap hm hm1 hd hd' he he' hp heq hfit

/-- Joint bound and both directions of the moving-window criterion using
only the deficit, second moment and quadratic coupling costs for the trials.
The smallness thresholds for d are explicit. -/
theorem sharp_law {η R : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ → ℝ} {m v ρ A B : ℝ},
      Bounds a b A B → R*B ≤ A → 0 < ρ → ρ ≤ 1 → (∀ᵐ t ∂μ, ρ ≤ b t - a t) →
      η ≤ m → m ≤ 1-η → energy a ≤ v → v ≤ energy b →
      ∃ r τ h, OnArc a b m r τ h ∧ maximizer a b m v (law h) ∧
      ∀ {δ e : ℝ}, 0 ≤ δ → δ ≤ η^2/4 → 0 ≤ e → e ≤ η^2/4 →
        let S := sSup (lawTrials a b m v A δ e)
        let D := |v - energy (arc a b m 1)|
        ρ^4*(c*scaleSq r τ δ e)^3/4096 ≤ S ∧
        S ≤ 16*(20*(B/A)^2/η)^3*(scaleSq r τ δ e)^3 ∧
        ∀ u d : ℝ, 0 < u → 0 < d → δ+e = u^3 →
          (4*u ≤ d^2 → 16*(20*(B/A)^2/η)^3*((d*u)^2)^3 ≤ S →
            A*ρ/6*(d*u/2)^2 ≤ D ∧ D*d^4 ≤ B/2*u^2) ∧
          (u/d^2+(d*u)^2 ≤ η → B/2*(d*u)^2 ≤ D → D*d^4 ≤ A*ρ/6*u^2 →
            ρ^4*(c*(d*u)^2)^3/4096 ≤ S) := by
  obtain ⟨c,hc,main⟩ := sharp_band hη hη' hR
  refine ⟨c,hc,?_⟩
  intro a b m v ρ A B H hr hw hw' hgap hm hm1 hv hv'
  have hp := hη.trans_le hm
  have hp' : m < 1 := by linarith
  obtain ⟨r,τ,h,ha,hh,⟨hl,hu⟩,E⟩ := main H hr hw hw' hgap hm hm1 hv hv'
  have hr' : r ≤ 1-η := by
    rcases ha.2.2 with h|h <;> rw [h.1] <;> linarith
  refine ⟨r,τ,h,ha,(best_iff H hp hp' hh.1).mpr hh,?_⟩
  intro δ e hd hd' he he'
  dsimp only
  rw [trials_eq H hp hp']
  obtain ⟨low,high⟩ := trial_sup hh E hd hd' he he'
  refine ⟨low, high, ?_⟩
  intro u d hup hdp hs
  exact ⟨worst_necessary H hη hw ha hh hl hu E hd hd' he he' hup hdp hs,
    worst_sufficient H hw hc hr' ha hh hl hu E hd hd' he he' hup hdp hs⟩

end RankOT
