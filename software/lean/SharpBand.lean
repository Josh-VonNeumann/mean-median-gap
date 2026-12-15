import BandModel
import Localization
import WindowBlocks

/-!
# Uniform stability in a positive normalized slope band

The variable v is the prescribed variance of the reference. The competitor
may have variance error up to A e. The three error coordinates are the square
of the L¹ slope error, the first absolute centered difference, and the fourth
power of the L² centered difference. The sharpness statements construct
actual feasible slopes, even with the extra restriction on the sign of the deficit.
-/

noncomputable section
open MeasureTheory Set Gram Filter
namespace Canc.Band

/-- The uniform perturbation statement proved by the block constructions. -/
def Windows (η ρ A B c : ℝ) : Prop :=
  ∀ {r τ δ e : ℝ} {T : (ℝ → ℝ) → ℝ → ℝ},
    η ≤ r → r ≤ 1-η → r ≤ τ → τ ≤ 1 →
    0 ≤ δ → δ ≤ η^2/4 → 0 ≤ e → e ≤ η^2/4 →
    BlockModel r τ ρ A B T → Window (BlockSet r τ ρ A δ e T) ρ (c * scaleSq r τ δ e)

/-- r denotes the oriented split rank. -/
def OnArc (a b : ℝ → ℝ) (m r τ : ℝ) (h : ℝ → ℝ) : Prop :=
  τ ≤ 1 ∧ r ≤ τ ∧
    ((r = m ∧ h = arc a b m τ) ∨ (r = 1-m ∧ h = upperArc a b m τ))

/-- The common constant c is chosen before the band, rank, variance and budgets. -/
def Estimates (a b : ℝ → ℝ) (m r τ η ρ A B c : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ {δ e : ℝ}, 0 ≤ δ → δ ≤ η^2/4 → 0 ≤ e → e ≤ η^2/4 →
    (∀ g, Fits a b g → score m h - score m g ≤ δ → |energy g - energy h| ≤ A*e →
      Small (20*(B/A)^2/η) (scaleSq r τ δ e) g h) ∧
    ∃ g, Fits a b g ∧ Within m A δ e g h ∧ Large ρ (c * scaleSq r τ δ e) g h

def trials (a b : ℝ → ℝ) (m v A δ e : ℝ) : Set ℝ :=
  {x | ∃ h g, BestAt a b m v h ∧ Fits a b g ∧ score m h - score m g ≤ δ ∧
    |energy g - v| ≤ A*e ∧ x = fourth g h}

def allTrials (a b : ℝ → ℝ) (m A δ e : ℝ) : Set ℝ :=
  {x | ∃ v, x ∈ trials a b m v A δ e}

variable {a b g h k : ℝ → ℝ} {A B η m r τ ρ c δ e v : ℝ}

theorem best_unique (hh : BestAt a b m v h) (hk : BestAt a b m v k) :
    k =ᵐ[μ] h :=
  (hh.2.2 k hk.1 hk.2.1).2 (hk.2.2 h hh.1 hh.2.1).1

theorem fourth_congr (g : ℝ → ℝ) (he : k =ᵐ[μ] h) : fourth g k = fourth g h := by
  have hx (x : ℝ) : changeQ k x = changeQ h x := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    exact congrArg (fun z => step t x * z) ht
  unfold fourth
  simp_rw [hx]

theorem estimates_on_arc (H : Bounds a b A B) (hη : 0 < η) (hρ : 0 < ρ) (hc : 0 < c)
    (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t) (W : Windows η ρ A B c)
    (hm : η ≤ m) (hm1 : m ≤ 1-η) (ha : OnArc a b m r τ h) :
    Estimates a b m r τ η ρ A B c h := by
  intro δ e hd hd' he he'
  rcases ha with ⟨ht, hr, ⟨rfl, rfl⟩|⟨rfl,rfl⟩⟩
  · refine ⟨fun _ hg => lower_upper_rates H hg hη hm hr ht hd he, ?_⟩
    exact lower_of_window H hw hρ.le (mul_nonneg hc.le (scale_nonneg hr hd he))
      (W hm hm1 hr ht hd hd' he he' (lower_model H hw _ _))
  · have hmr : η ≤ 1-m := by linarith
    have hur : 1-m ≤ 1-η := by linarith
    have hw' : ∀ᵐ t ∂μ, ρ ≤ turn b t - turn a t :=
      turn_ae (p := fun t => ρ ≤ b t - a t) hw
    refine ⟨fun _ hg => upper_upper_rates H hg hη hmr hr ht hd he, ?_⟩
    exact upper_of_window H hw hρ.le (mul_nonneg hc.le (scale_nonneg hr hd he))
      (W hmr hur hr ht hd hd' he he' (upper_model H.reflect hw' _ _))

theorem onArc_exists (H : Bounds a b A B) (hm : 0 < m) (hm1 : m < 1)
    (hv : energy a ≤ v) (hv' : v ≤ energy b) :
    ∃ r τ h, OnArc a b m r τ h ∧ BestAt a b m v h := by
  rcases best_exists H hm hm1 hv hv' with ⟨τ,ht,hh⟩|⟨τ,ht,hh⟩
  · exact ⟨m,τ,_,⟨ht.2,ht.1,Or.inl ⟨rfl,rfl⟩⟩,hh⟩
  · exact ⟨1-m,τ,_,⟨ht.2,ht.1,Or.inr ⟨rfl,rfl⟩⟩,hh⟩

theorem trial_bounds (hh : BestAt a b m v h) (E : Estimates a b m r τ η ρ A B c h)
    (hd : 0 ≤ δ) (hd' : δ ≤ η^2/4) (he : 0 ≤ e) (he' : e ≤ η^2/4) :
    (∀ x ∈ trials a b m v A δ e, x ≤ 16*(20*(B/A)^2/η)^3*(scaleSq r τ δ e)^3) ∧
    ∃ x ∈ trials a b m v A δ e, ρ^4*(c * scaleSq r τ δ e)^3/4096 ≤ x := by
  obtain ⟨hu, g, hg, hbudget, hlarge⟩ := E hd hd' he he'
  constructor
  · rintro _ ⟨k, f, hk, hf, hgap, hv, rfl⟩
    have hc := best_unique hh hk
    rw [score_congr hc] at hgap
    rw [← hh.2.1] at hv
    rw [fourth_congr f hc]
    exact (hu f hf hgap hv).2.2
  · refine ⟨fourth g h, ⟨h,g,hh,hg,hbudget.1.2,?_,rfl⟩,hlarge.2.2⟩
    rw [← hh.2.1]
    exact hbudget.2

theorem trial_sup (hh : BestAt a b m v h) (E : Estimates a b m r τ η ρ A B c h)
    (hd : 0 ≤ δ) (hd' : δ ≤ η^2/4) (he : 0 ≤ e) (he' : e ≤ η^2/4) :
    ρ^4*(c * scaleSq r τ δ e)^3/4096 ≤ sSup (trials a b m v A δ e) ∧
    sSup (trials a b m v A δ e) ≤ 16*(20*(B/A)^2/η)^3*(scaleSq r τ δ e)^3 := by
  obtain ⟨hu,x,hx,hl⟩ := trial_bounds hh E hd hd' he he'
  exact ⟨hl.trans (le_csSup ⟨_,hu⟩ hx), csSup_le ⟨x,hx⟩ hu⟩

/-- Uniform upper bound over every pair of genuine slopes with the specified budgets.
The lower witness moves along the lower branch by q = u, where u³ = δ+e. -/
theorem all_sup_of_windows (H : Bounds a b A B) (hη : 0 < η) (hρ : 0 < ρ)
    (hc : 0 < c) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t) (W : Windows η ρ A B c)
    (hm : η ≤ m) (hm1 : m ≤ 1-η) (hd : 0 ≤ δ) (hd' : δ ≤ η^2/4)
    (he : 0 ≤ e) (he' : e ≤ η^2/4) {u : ℝ} (hu : 0 < u) (hs : δ+e = u^3)
    (hsmall : u + u^2 ≤ 1-m) :
    ρ^4*c^3/4096 * (δ+e)^2 ≤ sSup (allTrials a b m A δ e) ∧
    sSup (allTrials a b m A δ e) ≤ 1024*(20*(B/A)^2/η)^3*(δ+e)^2 := by
  have hA := H.pos
  have hB := H.pos.trans_le H.le
  have hpm := hη.trans_le hm
  have hpm' : m < 1 := by linarith
  have hu' : u ≤ 1 := by linarith only [hsmall,sq_nonneg u,hpm]
  have hup : ∀ x ∈ allTrials a b m A δ e, x ≤ 1024*(20*(B/A)^2/η)^3*(δ+e)^2 := by
    rintro x ⟨v,hx⟩
    have hxc := hx
    obtain ⟨k,_,hk,_⟩ := hxc
    obtain ⟨hv,hv'⟩ := (feasible_energy H hpm hpm' v).mp ⟨k,hk.1,hk.2.1⟩
    obtain ⟨r,τ,h,ha,hh⟩ := onArc_exists H hpm hpm' hv hv'
    have E : Estimates _ _ _ _ _ _ _ _ _ _ _ := fun {_ _} => estimates_on_arc H hη hρ hc hw W hm hm1 ha
    have hub := (trial_bounds hh E hd hd' he he').1 x hx
    refine hub.trans ?_
    calc
      _ ≤ 16*(20*(B/A)^2/η)^3*(4*u^2)^3 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (scale_nonneg ha.2.1 hd he)
            (uniform_scale ha.1 hd he hu hs hu') 3) (by positivity)
      _ = _ := by rw [hs]; ring
  have hmu : m ≤ 1-u := by linarith only [hsmall,sq_nonneg u]
  have htu : 1-u ≤ 1 := sub_le_self _ hu.le
  have ha : OnArc a b m m (1-u) (arc a b m (1-u)) :=
    ⟨htu,hmu,Or.inl ⟨rfl,rfl⟩⟩
  have E : Estimates _ _ _ _ _ _ _ _ _ _ _ := fun {_ _} => estimates_on_arc H hη hρ hc hw W hm hm1 ha
  obtain ⟨x,hx,hl⟩ := (trial_bounds (lower_best H hpm hmu htu) E hd hd' he he').2
  have hex : x ∈ allTrials a b m A δ e := ⟨_,hx⟩
  refine ⟨?_, csSup_le ⟨x,hex⟩ hup⟩
  have hz := window_sufficient (τ := 1-u) (m := m) he hu
    (show (0:ℝ) < 1 by norm_num) hs (by linarith) (by linarith) (by linarith)
  rw [one_mul] at hz
  calc
    _ = ρ^4*(c*u^2)^3/4096 := by rw [hs]; ring
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz hc.le) 3)
        (by positivity : 0 ≤ ρ^4)) (by positivity : (0:ℝ) ≤ 4096)).trans hl
    _ ≤ _ := le_csSup ⟨_,hup⟩ hex


/-- The joint estimate on normalized slopes. For each target level this
supplies an actual optimizer, both sharp bounds for each of the three error
coordinates and the comparison between the energy offset and (1−τ)².
The constant c is chosen using only the rank margin η and ratio floor R. -/
theorem sharp_band {R : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ → ℝ} {m v ρ A B : ℝ},
      Bounds a b A B → R*B ≤ A → 0 < ρ → ρ ≤ 1 → (∀ᵐ t ∂μ, ρ ≤ b t - a t) →
      η ≤ m → m ≤ 1-η → energy a ≤ v → v ≤ energy b →
      ∃ r τ h, OnArc a b m r τ h ∧ BestAt a b m v h ∧
        (A*ρ/6 * (1-τ)^2 ≤ |v - energy (arc a b m 1)| ∧
         |v - energy (arc a b m 1)| ≤ B/2 * (1-τ)^2) ∧
        Estimates a b m r τ η ρ A B c h := by
  obtain ⟨c,hc,L⟩ := block_lower_uniform hη hη' hR
  refine ⟨c,hc,?_⟩
  intro a b m v ρ A B H hr hρ hρ' hw hm hm1 hv hv'
  have hpm := hη.trans_le hm
  have hpm' : m < 1 := by linarith
  have W : Windows η ρ A B c := by
    intro r τ δ e T
    exact L hρ hρ' H.pos (H.pos.trans_le H.le) hr
  obtain ⟨r,τ,h,ha,hh⟩ := onArc_exists H hpm hpm' hv hv'
  refine ⟨r,τ,h,ha,hh,?_,fun {_ _} => estimates_on_arc H hη hρ hc hw W hm hm1 ha⟩
  rw [← hh.2.1]
  rcases ha with ⟨ht,hrank,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact lower_distance H hpm hrank ht hρ hw
  · exact upper_distance H hpm' hrank ht hρ hw

/-- Bounds on the true supremum over variances and feasible competitors.
At exact variance (e = 0) the fourth power has order δ². -/
theorem sharp_uniform {R : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ → ℝ} {m ρ A B δ e u : ℝ},
      Bounds a b A B → R*B ≤ A → 0 < ρ → ρ ≤ 1 → (∀ᵐ t ∂μ, ρ ≤ b t - a t) →
      η ≤ m → m ≤ 1-η → 0 ≤ δ → δ ≤ η^2/4 → 0 ≤ e → e ≤ η^2/4 →
      0 < u → δ+e = u^3 → u + u^2 ≤ 1-m →
      ρ^4*c^3/4096 * (δ+e)^2 ≤ sSup (allTrials a b m A δ e) ∧
      sSup (allTrials a b m A δ e) ≤ 1024*(20*(B/A)^2/η)^3*(δ+e)^2 := by
  obtain ⟨c,hc,L⟩ := block_lower_uniform hη hη' hR
  refine ⟨c,hc,?_⟩
  intro a b m ρ A B δ e u H hr hρ hρ' hw hm hm1 hd hd' he he' hu hs hsmall
  have W : Windows η ρ A B c := by
    intro r τ δ e T
    exact L hρ hρ' H.pos (H.pos.trans_le H.le) hr
  exact all_sup_of_windows H hη hρ hc hw W hm hm1 hd hd' he he' hu hs hsmall

/-- At a distinct interior switch, δ sufficiently small gives the
fixed-level fourth-power rate δ³. -/
theorem fixed_trial (hh : BestAt a b m v h) (E : Estimates a b m r τ η ρ A B c h)
    (hd : 0 ≤ δ) (hd' : δ ≤ η^2/4) (ht : τ < 1)
    (hs : δ ≤ (1-τ)^3) (hz : δ ≤ (1-τ)*(τ-r)) :
    ρ^4*(c*(δ/(1-τ)))^3/4096 ≤ sSup (trials a b m v A δ 0) ∧
    sSup (trials a b m v A δ 0) ≤ 16*(20*(B/A)^2/η)^3*(δ/(1-τ))^3 := by
  have h := trial_sup hh E hd hd' le_rfl (by positivity)
  rwa [fixed_interior hd ht hs hz] at h

theorem peak_trial (hh : BestAt a b m v h) (E : Estimates a b m r 1 η ρ A B c h)
    (hd : 0 ≤ δ) (hd' : δ ≤ η^2/4) (hz : δ ≤ 1-r) :
    ρ^4*(c*δ)^3/4096 ≤ sSup (trials a b m v A δ 0) ∧
    sSup (trials a b m v A δ 0) ≤ 16*(20*(B/A)^2/η)^3*δ^3 := by
  have h := trial_sup hh E hd hd' le_rfl (by positivity)
  rwa [fixed_peak_scale hd hz] at h


/-- Necessity for the actual supremum at level v. A fixed positive
fraction of the uniform fourth-power scale forces the stated window. -/
theorem worst_necessary (H : Bounds a b A B) (hη : 0 < η) (hρ : 0 < ρ)
    (ha : OnArc a b m r τ h) (hh : BestAt a b m v h)
    (hlo : A*ρ/6 * (1-τ)^2 ≤ |v - energy (arc a b m 1)|)
    (hhi : |v - energy (arc a b m 1)| ≤ B/2 * (1-τ)^2)
    (E : Estimates a b m r τ η ρ A B c h)
    (hd : 0 ≤ δ) (hd' : δ ≤ η^2/4) (he : 0 ≤ e) (he' : e ≤ η^2/4)
    {u d : ℝ} (hu : 0 < u) (hdp : 0 < d) (hs : δ+e = u^3) (htiny : 4*u ≤ d^2)
    (hlarge : 16*(20*(B/A)^2/η)^3*((d*u)^2)^3 ≤ sSup (trials a b m v A δ e)) :
    A*ρ/6*(d*u/2)^2 ≤ |v - energy (arc a b m 1)| ∧
    |v - energy (arc a b m 1)| * d^4 ≤ B/2*u^2 := by
  have hA := H.pos
  have hB := H.pos.trans_le H.le
  have hsc : (d*u)^2 ≤ scaleSq r τ δ e :=
    le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (scale_nonneg ha.2.1 hd he)
      (le_of_mul_le_mul_left (hlarge.trans (trial_sup hh E hd hd' he he').2)
        (by positivity : 0 < 16*(20*(B/A)^2/η)^3))
  exact variance_window ha.1 he hu hdp hs htiny hsc (by positivity) (by positivity) hlo hhi

/-- Sufficiency for the actual supremum at level v. The smallness
condition excludes the ends of the feasible variance interval. -/
theorem worst_sufficient (H : Bounds a b A B) (hρ : 0 < ρ) (hc : 0 < c)
    (hr : r ≤ 1-η) (ha : OnArc a b m r τ h) (hh : BestAt a b m v h)
    (hlo : A*ρ/6 * (1-τ)^2 ≤ |v - energy (arc a b m 1)|)
    (hhi : |v - energy (arc a b m 1)| ≤ B/2 * (1-τ)^2)
    (E : Estimates a b m r τ η ρ A B c h)
    (hd : 0 ≤ δ) (hd' : δ ≤ η^2/4) (he : 0 ≤ e) (he' : e ≤ η^2/4)
    {u d : ℝ} (hu : 0 < u) (hdp : 0 < d) (hs : δ+e = u^3)
    (htiny : u/d^2 + (d*u)^2 ≤ η)
    (hl : B/2*(d*u)^2 ≤ |v - energy (arc a b m 1)|)
    (hupp : |v - energy (arc a b m 1)| * d^4 ≤ A*ρ/6*u^2) :
    ρ^4*(c*(d*u)^2)^3/4096 ≤ sSup (trials a b m v A δ e) := by
  have hA := H.pos
  have hB := H.pos.trans_le H.le
  have hsq : ((1-τ)*d^2)^2 ≤ u^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < A*ρ/6 by positivity)
    linarith only [hupp, mul_le_mul_of_nonneg_right hlo (show 0 ≤ d^4 by positivity)]
  have hq : 1-τ ≤ u/d^2 := (le_div_iff₀ (sq_pos_of_pos hdp)).mpr (le_of_sq_le_sq hsq hu.le)
  have hz : (d*u)^2 ≤ τ-r := by linarith only [htiny,hq,hr]
  have hsc := variance_window_converse ha.1 he hu hdp hs hz
    (show 0 < A*ρ/6 by positivity) (show 0 < B/2 by positivity) hlo hhi hl hupp
  refine le_trans ?_ (trial_sup hh E hd hd' he he').1
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsc hc.le) 3)
      (by positivity)) (by positivity)

end Canc.Band
