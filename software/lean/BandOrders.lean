import AllOrders
import SharpBand
import WindowBlocks

/-!
# All rank orders for genuine slope competitors

The uniform scale and the candidate optimizer precede both tolerances.
One admissible witness gives the lower bound at every real order
simultaneously and also at the essential supremum.
-/

noncomputable section
open MeasureTheory Set Gram Filter

namespace Canc.Band

variable {a b g h f : ℝ → ℝ} {A B η ρ m r τ v c δ e T : ℝ}

private theorem transport_lower (hl : OrdersLower (turn f) ρ T) :
    OrdersLower f ρ T := by
  constructor
  · intro D hd hbound
    exact hl.1 D hd (turn_ae (p := fun x => |f x| ≤ D) hbound)
  · intro p hp
    obtain ⟨hi,hlo,hn⟩ := hl.2 p hp
    have hi' := turn_integrable (g := turn (fun x => |f x|^p)) hi
    rw [turn_turn] at hi'
    refine ⟨hi',?_⟩
    rw [← turn_integral (fun x => |f x|^p)]
    exact ⟨hlo,hn⟩

private theorem transfer {F : (ℝ → ℝ) → ℝ → ℝ} (hf : f ∈ BlockSet m τ ρ A δ e F)
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hsum : F f = fun t => g t + h t) (hdiff : f = fun t => g t - h t)
    (hl : OrdersLower (changeQ f) ρ T) :
    Within m A δ e g h ∧ OrdersLower (fun x => changeQ g x - changeQ h x) ρ T := by
  have hd := hf.2.1
  have hv := hf.2.2
  rw [hsum,hdiff,variance_identity hg hh] at hv
  rw [hdiff] at hd
  rw [hdiff,show changeQ (fun t => g t - h t) =
      (fun x => changeQ g x - changeQ h x) from funext (changeQ_sub hg hh)] at hl
  refine ⟨⟨?_,hv⟩,hl⟩
  rw [← deficit_score hg hh]
  exact hd

theorem lower_orders_window (H : Bounds a b A B) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t)
    (hρ : 0 ≤ ρ) (hwin : Window (BlockSet m τ ρ A δ e (addSum (arc a b m τ))) ρ T) :
    ∃ g, Fits a b g ∧ Within m A δ e g (arc a b m τ) ∧
      OrdersLower (fun x => changeQ g x - changeQ (arc a b m τ) x) ρ (Real.sqrt T / 4) := by
  obtain ⟨f,hf,_,hl,_⟩ := hwin.all_orders hρ
  have hg := add_fits H hw hf.1
  have hh := H.left_fits.arc_fits H.right_fits m τ
  exact ⟨_,hg,transfer hf hg.1 hh.1 rfl (by funext t; dsimp; ring) hl⟩

theorem upper_orders_window (H : Bounds a b A B) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t)
    (hρ : 0 ≤ ρ) (hwin : Window (BlockSet (1-m) τ ρ A δ e
      (subSum (arc (turn b) (turn a) (1-m) τ))) ρ T) :
    ∃ g, Fits a b g ∧ Within m A δ e g (upperArc a b m τ) ∧
      OrdersLower (fun x => changeQ g x - changeQ (upperArc a b m τ) x) ρ (Real.sqrt T / 4) := by
  obtain ⟨f,hf,_,hl,_⟩ := hwin.all_orders hρ
  have hw' : ∀ᵐ t ∂μ, ρ ≤ turn b t - turn a t :=
    turn_ae (p := fun t => ρ ≤ b t - a t) hw
  let k := arc (turn b) (turn a) (1-m) τ
  let u := fun t => k t - f t
  have hu : Fits (turn a) (turn b) u := sub_fits H.reflect hw' hf.1
  have hk := H.reflect.right_fits.arc_fits H.reflect.left_fits (1-m) τ
  have hg := hu.reflect
  rw [turn_turn, turn_turn] at hg
  have hpair := transfer hf hk.1 hu.1 rfl
    (show f = fun t => k t - u t from by funext t; unfold u; ring) hl
  refine ⟨turn u,hg,turn_within.mp ?_,transport_lower ?_⟩
  · rw [upperArc,turn_turn,turn_turn]
    exact hpair.1
  · have hx : turn (fun x => changeQ (turn u) x - changeQ (upperArc a b m τ) x) =
        (fun x => changeQ k x - changeQ u x) := by
      funext x
      change changeQ (turn u) (1-x) - changeQ (turn k) (1-x) = _
      rw [changeQ_turn,changeQ_turn,sub_sub_cancel,neg_sub_neg]
    rw [hx]
    exact hpair.2

/-- Both estimates concern the same maximizing slope. The upper estimate
uses a one-sided deficit. The lower witness also has nonnegative deficit. -/
def OrdersAt (a b : ℝ → ℝ) (m r τ η ρ A B c : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ {δ e : ℝ}, 0 ≤ δ → δ ≤ η^2/4 → 0 ≤ e → e ≤ η^2/4 →
    let C := 20*(B/A)^2/η
    let L₂ := scaleSq r τ δ e
    (∀ g, Fits a b g → score m h - score m g ≤ δ → |energy g - energy h| ≤ A*e →
      OrdersUpper (fun x => changeQ g x - changeQ h x) (C+4*Real.sqrt C) (Real.sqrt L₂)) ∧
    ∃ g, Fits a b g ∧ Within m A δ e g h ∧
      OrdersLower (fun x => changeQ g x - changeQ h x) ρ (Real.sqrt (c*L₂)/4)

theorem orders_on_arc (H : Bounds a b A B) (hη : 0 < η) (hρ : 0 < ρ) (hc : 0 < c)
    (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t) (W : Windows η ρ A B c)
    (hm : η ≤ m) (hm1 : m ≤ 1-η) (ha : OnArc a b m r τ h) (hh : Fits a b h) :
    OrdersAt a b m r τ η ρ A B c h := by
  intro δ e hd hd' he he' C L₂
  constructor
  · intro g hg hgap hvar
    have hs := (estimates_on_arc H hη hρ hc hw W hm hm1 ha hd hd' he he').1 g hg hgap hvar
    exact mass_to_orders hg.1 hh.1 (by unfold C; positivity) (scale_nonneg ha.2.1 hd he)
      hs.1 hs.2.1
  · rcases ha with ⟨ht,hr,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact lower_orders_window H hw hρ.le
        (W hm hm1 hr ht hd hd' he he' (lower_model H hw _ _))
    · have hmr : η ≤ 1-m := by linarith
      have hur : 1-m ≤ 1-η := by linarith
      have hw' : ∀ᵐ t ∂μ, ρ ≤ turn b t - turn a t :=
        turn_ae (p := fun t => ρ ≤ b t - a t) hw
      exact upper_orders_window H hw hρ.le
        (W hmr hur hr ht hd hd' he he' (upper_model H.reflect hw' _ _))

/-- Sharp rank estimates for all real orders and the essential supremum
on both branches of every band covered by the normalized hypotheses. -/
theorem sharp_orders {R : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ → ℝ} {m v ρ A B : ℝ},
      Bounds a b A B → R*B ≤ A → 0 < ρ → ρ ≤ 1 → (∀ᵐ t ∂μ, ρ ≤ b t - a t) →
      η ≤ m → m ≤ 1-η → energy a ≤ v → v ≤ energy b →
      ∃ r τ h, OnArc a b m r τ h ∧ BestAt a b m v h ∧
        OrdersAt a b m r τ η ρ A B c h := by
  obtain ⟨c,hc,L⟩ := block_lower_uniform hη hη' hR
  refine ⟨c,hc,?_⟩
  intro a b m v ρ A B H hr hρ hρ' hw hm hm1 hv hv'
  have W : Windows η ρ A B c := by
    intro r τ δ e T
    exact L hρ hρ' H.pos (H.pos.trans_le H.le) hr
  obtain ⟨r,τ,h,ha,hh⟩ := onArc_exists H (hη.trans_le hm) (by linarith) hv hv'
  exact ⟨r,τ,h,ha,hh,fun {_ _} => orders_on_arc H hη hρ hc hw W hm hm1 ha hh.1⟩

/-- Only the centered part of the ceiling result. At the lower bound
the matched competitor has precisely the energy of the reference,
which may lie below the ceiling. -/
def CeilingOrders (a b : ℝ → ℝ) (m τ η ρ A B c V : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ η^2/4 →
    let C := 20*(B/A)^2/η*(1+B/A)
    let L₂ := scaleSq m τ δ 0
    (∀ g, Fits a b g → score m h - score m g ≤ δ → energy g ≤ V →
      OrdersUpper (fun x => changeQ g x - changeQ h x) (C+4*Real.sqrt C) (Real.sqrt L₂)) ∧
    ∃ g, Fits a b g ∧ score m h - score m g ∈ Icc 0 δ ∧ energy g = energy h ∧
      OrdersLower (fun x => changeQ g x - changeQ h x) ρ (Real.sqrt (c*L₂)/4)

theorem centered_ceiling_at {V : ℝ} (H : Bounds a b A B) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hρ : 0 < ρ) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t) (W : Windows η ρ A B c)
    (hm : η ≤ m) (hm1 : m ≤ 1-η) (ht : τ ∈ Icc m (1:ℝ))
    (hb : τ < 1 → V ≤ energy (arc a b m τ)) :
    CeilingOrders a b m τ η ρ A B c V (arc a b m τ) := by
  intro δ hd hd' C L₂
  constructor
  · intro g hg hgap hvar
    have hh := H.left_fits.arc_fits H.right_fits m τ
    rw [← deficit_score hg.1 hh.1] at hgap
    have hdm : δ ≤ 1-m := by nlinarith
    exact ceiling_orders hg.1 hh.1 H.pos H.le (H.sum_lo hg hh) (H.sum_hi hg hh)
      (hη.trans_le hm) ht.1 ht.2 (lower_sign hg m τ) (H.unit_diff hg hh)
      (fun hp => hvar.trans (hb hp)) hgap hd hdm hη hm
  · obtain ⟨g,hg,hwithin,hlo⟩ := lower_orders_window H hw hρ.le
      (W hm hm1 ht.1 ht.2 hd hd' le_rfl (by positivity) (lower_model H hw _ _))
    have he := hwithin.2
    rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at he
    exact ⟨g,hg,hwithin.1,he,hlo⟩

/-- All centered orders for every feasible variance ceiling, including
the slack regime and the minimum admissible energy. -/
theorem sharp_ceiling_orders {R : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ → ℝ} {m V ρ A B : ℝ},
      Bounds a b A B → R*B ≤ A → 0 < ρ → ρ ≤ 1 → (∀ᵐ t ∂μ, ρ ≤ b t - a t) →
      η ≤ m → m ≤ 1-η → energy a ≤ V →
      ∃ τ ∈ Icc m (1:ℝ), BestBelow a b m V (arc a b m τ) ∧
        energy (arc a b m τ) = min V (energy (arc a b m 1)) ∧
        CeilingOrders a b m τ η ρ A B c V (arc a b m τ) := by
  obtain ⟨c,hc,L⟩ := block_lower_uniform hη hη' hR
  refine ⟨c,hc,?_⟩
  intro a b m V ρ A B H hr hρ hρ' hw hm hm1 hv
  have W : Windows η ρ A B c := by
    intro r τ δ e T
    exact L hρ hρ' H.pos (H.pos.trans_le H.le) hr
  have hm' : m ≤ 1 := by linarith
  rcases le_total (energy (arc a b m 1)) V with h | h
  · have hx : (1:ℝ) < 1 → V ≤ energy (arc a b m 1) :=
      fun hn => (lt_irrefl _ hn).elim
    exact ⟨1,⟨hm',le_rfl⟩,lower_ceiling H (hη.trans_le hm) hm' le_rfl h hx,
      (min_eq_right h).symm,fun {_} => centered_ceiling_at H hη hη' hρ hw W hm hm1
        ⟨hm',le_rfl⟩ hx⟩
  · obtain ⟨τ,ht,hopt,hmin⟩ := ceiling_exists H (hη.trans_le hm) hm' hv
    have he : V ≤ energy (arc a b m τ) := by rw [hmin,min_eq_left h]
    exact ⟨τ,ht,hopt,hmin,fun {_} =>
      centered_ceiling_at H hη hη' hρ hw W hm hm1 ht (fun _ => he)⟩

end Canc.Band
