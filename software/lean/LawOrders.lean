import MaxCost
import MongeValues
import BandOrders

/-!
# Sharp transport bounds at every order

The distances below use all Borel couplings. One competitor simultaneously
witnesses all the lower bounds with nonnegative deficit.
-/

noncomputable section
open Set MeasureTheory Gram Canc Canc.Band
namespace RankOT

def Wp (P Q : Measure ℝ) (p : ℝ) : ℝ :=
  (sInf (generalCosts (fun x y => |x-y|^p) P Q))^(p⁻¹)

def upperLaw (P Q : Measure ℝ) (K L : ℝ) : Prop :=
  Winfty P Q ≤ K*L ∧ ∀ p : ℝ, 1 ≤ p → Wp P Q p ≤ K*L^((1:ℝ)+p⁻¹)

def lowerLaw (P Q : Measure ℝ) (ρ D : ℝ) : Prop :=
  ρ*D ≤ Winfty P Q ∧ ∀ p : ℝ, 1 ≤ p → ρ*D^((1:ℝ)+p⁻¹) ≤ Wp P Q p

variable {a b g h : ℝ → ℝ} {A B ρ K D L η : ℝ}

theorem power_identity (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h)
    (p : ℝ) (hp : 1 ≤ p) : Wp (law g) (law h) p =
      (∫ t, |changeQ g t-changeQ h t|^p ∂μ)^(p⁻¹) := by
  rw [Wp,(minimum_power hg.1 hh.1 (nonneg H hg) (nonneg H hh) p hp).csInf_eq]

theorem upper_law (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h)
    (hu : OrdersUpper (fun t => changeQ g t - changeQ h t) K L) :
    upperLaw (law g) (law h) K L := by
  refine ⟨max_upper hg.1 hh.1 (nonneg H hg) (nonneg H hh) hu,?_⟩
  intro p hp
  rw [power_identity H hg hh p hp]
  exact (hu.2 p hp).2.2

theorem lower_law (H : Bounds a b A B) (hg : Fits a b g) (hh : Fits a b h)
    (hl : OrdersLower (fun t => changeQ g t - changeQ h t) ρ D) :
    lowerLaw (law g) (law h) ρ D := by
  refine ⟨max_lower hg.1 hh.1 (nonneg H hg) (nonneg H hh) hl,?_⟩
  intro p hp
  rw [power_identity H hg hh p hp]
  exact (hl.2 p hp).2.2

theorem sharp_all_laws {R : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ → ℝ} {m v ρ A B : ℝ},
      Bounds a b A B → R*B ≤ A → 0 < ρ → ρ ≤ 1 → (∀ᵐ t ∂μ, ρ ≤ b t - a t) →
      η ≤ m → m ≤ 1-η → energy a ≤ v → v ≤ energy b →
      ∃ r τ h, OnArc a b m r τ h ∧ maximizer a b m v (law h) ∧
      ∀ {δ e : ℝ}, 0 ≤ δ → δ ≤ η^2/4 → 0 ≤ e → e ≤ η^2/4 →
        let C := 20*(B/A)^2/η
        let L₂ := scaleSq r τ δ e
        (∀ P ∈ family a b, gap (law h) m - gap P m ≤ δ → |second P-v| ≤ A*e →
          upperLaw P (law h) (C+4*Real.sqrt C) (Real.sqrt L₂)) ∧
        ∃ P ∈ family a b, gap (law h) m - gap P m ∈ Icc 0 δ ∧ |second P-v| ≤ A*e ∧
          lowerLaw P (law h) ρ (Real.sqrt (c*L₂)/4) := by
  obtain ⟨c,hc,S⟩ := sharp_orders hη hη' hR
  refine ⟨c,hc,?_⟩
  intro a b m v ρ A B H hr hρ hρ' hw hm hm1 hv hv'
  have hp := hη.trans_le hm
  have hm' : m < 1 := by linarith
  obtain ⟨r,τ,h,ha,hh,T⟩ := S H hr hρ hρ' hw hm hm1 hv hv'
  refine ⟨r,τ,h,ha,(best_iff H hp hm' hh.1).mpr hh,?_⟩
  intro δ e hd hd' he he' C L₂
  obtain ⟨hi,g,hg,hwg,hl⟩ := T hd hd' he he'
  constructor
  · rintro _ ⟨k,hk,rfl⟩ hgap hvar
    rw [gap_identity H hh.1 hp hm'.le,gap_identity H hk hp hm'.le] at hgap
    rw [second_eq H hk,← hh.2.1] at hvar
    exact upper_law H hk hh.1 (hi k hk hgap hvar)
  · refine ⟨law g,⟨g,hg,rfl⟩,?_,?_,lower_law H hg hh.1 hl⟩
    · rw [gap_identity H hh.1 hp hm'.le,gap_identity H hg hp hm'.le]
      exact hwg.1
    · rw [second_eq H hg,← hh.2.1]
      exact hwg.2

def belowMax (a b : ℝ → ℝ) (m V : ℝ) (P : Measure ℝ) : Prop :=
  P ∈ family a b ∧ second P ≤ V ∧
    ∀ Q ∈ family a b, second Q ≤ V → gap Q m ≤ gap P m

theorem sharp_ceiling_laws {R : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ → ℝ} {m V ρ A B : ℝ},
      Bounds a b A B → R*B ≤ A → 0 < ρ → ρ ≤ 1 → (∀ᵐ t ∂μ, ρ ≤ b t - a t) →
      η ≤ m → m ≤ 1-η → energy a ≤ V →
      ∃ τ ∈ Icc m (1:ℝ), ∃ Q, Q = law (arc a b m τ) ∧ belowMax a b m V Q ∧
      second Q = min V (energy (arc a b m 1)) ∧
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ η^2/4 →
        let C := 20*(B/A)^2/η*(1+B/A)
        let L₂ := scaleSq m τ δ 0
        (∀ P ∈ family a b, gap Q m - gap P m ≤ δ → second P ≤ V →
          upperLaw P Q (C+4*Real.sqrt C) (Real.sqrt L₂)) ∧
        ∃ P ∈ family a b, gap Q m - gap P m ∈ Icc 0 δ ∧ second P = second Q ∧
          lowerLaw P Q ρ (Real.sqrt (c*L₂)/4) := by
  obtain ⟨c,hc,S⟩ := sharp_ceiling_orders hη hη' hR
  refine ⟨c,hc,?_⟩
  intro a b m V ρ A B H hr hρ hρ' hw hm hm1 hv
  have hp := hη.trans_le hm
  have hm' : m ≤ 1 := by linarith
  obtain ⟨τ,ht,hh,hmn,T⟩ := S H hr hρ hρ' hw hm hm1 hv
  refine ⟨τ,ht,_,rfl,⟨⟨_,hh.1,rfl⟩,(second_eq H hh.1).trans_le hh.2.1,?_⟩,
    (second_eq H hh.1).trans hmn,?_⟩
  · rintro _ ⟨g,hg,rfl⟩ he
    rw [second_eq H hg] at he
    rw [gap_identity H hg hp hm',gap_identity H hh.1 hp hm']
    exact (hh.2.2 g hg he).1
  intro δ hd hd' C L₂
  obtain ⟨hi,g,hg,hdg,hvg,hl⟩ := T hd hd'
  constructor
  · rintro _ ⟨k,hk,rfl⟩ hgap hvar
    rw [gap_identity H hh.1 hp hm',gap_identity H hk hp hm'] at hgap
    rw [second_eq H hk] at hvar
    exact upper_law H hk hh.1 (hi k hk hgap hvar)
  · refine ⟨law g,⟨g,hg,rfl⟩,?_,?_,lower_law H hg hh.1 hl⟩
    · rw [gap_identity H hh.1 hp hm',gap_identity H hg hp hm']
      exact hdg
    · rw [second_eq H hg,second_eq H hh.1]
      exact hvg

end RankOT
