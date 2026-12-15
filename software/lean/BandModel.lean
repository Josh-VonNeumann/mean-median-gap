import Optimizer
import BlockModel

/-!
# From perturbation windows to actual slope competitors

The lower branch adds the signed perturbation to the reference.
On the reflected upper branch the perturbation is subtracted.
The potential in each model is evaluated at the true sum of slopes.
-/

noncomputable section
open MeasureTheory Set Gram Filter
namespace Canc.Band

def massSq (g h : ℝ → ℝ) : ℝ :=
  (∫ t, |g t - h t| ∂μ)^2

def first (g h : ℝ → ℝ) : ℝ :=
  ∫ x, |changeQ g x - changeQ h x| ∂μ

def fourth (g h : ℝ → ℝ) : ℝ :=
  (∫ x, (changeQ g x - changeQ h x)^2 ∂μ)^2

def Within (m A δ e : ℝ) (g h : ℝ → ℝ) : Prop :=
  score m h - score m g ∈ Icc 0 δ ∧ |energy g - energy h| ≤ A*e

def Large (ρ T : ℝ) (g h : ℝ → ℝ) : Prop :=
  ρ^2*T ≤ massSq g h ∧ ρ*T/16 ≤ first g h ∧ ρ^4*T^3/4096 ≤ fourth g h

def Small (C L₂ : ℝ) (g h : ℝ → ℝ) : Prop :=
  massSq g h ≤ 16*C*L₂ ∧ first g h ≤ C*L₂ ∧ fourth g h ≤ 16*C^3*L₂^3

variable {a b g h f : ℝ → ℝ} {A B η m τ ρ T C δ e : ℝ}

theorem turn_mass (g h : ℝ → ℝ) : massSq (turn h) (turn g) = massSq g h := by
  unfold massSq
  rw [← turn_integral (fun t => |g t - h t|)]
  simp_rw [turn, abs_sub_comm (h _) (g _)]

theorem turn_first (g h : ℝ → ℝ) : first (turn h) (turn g) = first g h := by
  unfold first
  rw [← turn_integral (fun x => |changeQ g x - changeQ h x|)]
  simp_rw [changeQ_turn, neg_sub_neg]

theorem turn_fourth (g h : ℝ → ℝ) : fourth (turn h) (turn g) = fourth g h := by
  unfold fourth
  rw [← turn_integral (fun x => (changeQ g x - changeQ h x)^2)]
  simp_rw [changeQ_turn, neg_sub_neg]

theorem turn_within : Within (1-m) A δ e (turn h) (turn g) ↔ Within m A δ e g h := by
  unfold Within
  rw [score_turn, score_turn, neg_sub_neg, energy_turn, energy_turn, abs_sub_comm]

theorem turn_large : Large ρ T (turn h) (turn g) ↔ Large ρ T g h := by
  unfold Large
  rw [turn_mass, turn_first, turn_fourth]

theorem turn_small : Small C T (turn h) (turn g) ↔ Small C T g h := by
  unfold Small
  rw [turn_mass, turn_first, turn_fourth]

/-- Direct estimate for arbitrary competitors in the original rank orientation. -/
theorem lower_upper_rates (H : Bounds a b A B) (hg : Fits a b g)
    (hη : 0 < η) (hm : η ≤ m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hd0 : 0 ≤ δ) (he : 0 ≤ e) (hd : score m (arc a b m τ) - score m g ≤ δ)
    (hv : |energy g - energy (arc a b m τ)| ≤ A*e) :
    Small (20*(B/A)^2/η) (scaleSq m τ δ e) g (arc a b m τ) := by
  have hh := H.left_fits.arc_fits H.right_fits m τ
  rw [← deficit_score hg.1 hh.1] at hd
  exact joint_rates hg.1 hh.1 H.pos H.le (H.sum_lo hg hh) (H.sum_hi hg hh)
    (hη.trans_le hm) hmτ ht (lower_sign hg m τ) (H.unit_diff hg hh)
    he hv hd hd0 hη hm (hmτ.trans ht)

theorem upper_upper_rates (H : Bounds a b A B) (hg : Fits a b g)
    (hη : 0 < η) (hm : η ≤ 1-m) (hmτ : 1-m ≤ τ) (ht : τ ≤ 1)
    (hd0 : 0 ≤ δ) (he : 0 ≤ e) (hd : score m (upperArc a b m τ) - score m g ≤ δ)
    (hv : |energy g - energy (upperArc a b m τ)| ≤ A*e) :
    Small (20*(B/A)^2/η) (scaleSq (1-m) τ δ e) g (upperArc a b m τ) := by
  let h := upperArc a b m τ
  have hh : Fits (turn a) (turn b) (turn h) := (upper_fits H m τ).reflect
  have hs := upper_sign hg.reflect (1-m) τ
  have hid : turn h = arc (turn b) (turn a) (1-m) τ := turn_turn _
  rw [← hid] at hs
  have hv' : |energy (turn h) - energy (turn g)| ≤ A*e := by
    rw [energy_turn, energy_turn, abs_sub_comm]
    exact hv
  have hd' : deficit (1-m) (turn h) (turn g) ≤ δ := by
    rw [deficit_score hh.1 hg.reflect.1, score_turn, score_turn, neg_sub_neg]
    exact hd
  apply turn_small.mp
  exact joint_rates hh.1 hg.reflect.1 H.pos H.le (H.reflect.sum_lo hh hg.reflect)
    (H.reflect.sum_hi hh hg.reflect) (hη.trans_le hm) hmτ ht hs (H.reflect.unit_diff hh hg.reflect)
    he hv' hd' hd0 hη hm (hmτ.trans ht)

def addSum (h f : ℝ → ℝ) : ℝ → ℝ := fun t => (h t + f t) + h t
def subSum (h f : ℝ → ℝ) : ℝ → ℝ := fun t => h t + (h t - f t)

/-- Adding an oriented perturbation on the first branch stays within the band. -/
theorem add_fits (H : Bounds a b A B) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t)
    (hf : AdmissibleBlock m τ ρ f) :
    Fits a b (fun t => arc a b m τ t + f t) := by
  have hh := H.left_fits.arc_fits H.right_fits m τ
  refine ⟨hh.1.add hf.1, ?_⟩
  filter_upwards [hw, hf.2] with t ht hx
  obtain ⟨lo,hi⟩ := abs_le.mp hx.1
  by_cases hr : t ∈ Ioc m τ
  · rw [arc, piecewise_eq_of_mem _ _ _ hr]
    constructor <;> linarith only [lo,ht,hx.2.2 hr.1 hr.2]
  · have hy : t ≤ m ∨ τ < t := by
      by_contra! he
      exact hr he
    rw [arc, piecewise_eq_of_not_mem _ _ _ hr]
    constructor <;> linarith only [hi,ht,hx.2.1 hy]

theorem sub_fits (H : Bounds a b A B) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t)
    (hf : AdmissibleBlock m τ ρ f) :
    Fits a b (fun t => arc b a m τ t - f t) := by
  have hh := H.right_fits.arc_fits H.left_fits m τ
  refine ⟨hh.1.sub hf.1, ?_⟩
  filter_upwards [hw, hf.2] with t ht hx
  obtain ⟨lo,hi⟩ := abs_le.mp hx.1
  by_cases hr : t ∈ Ioc m τ
  · rw [arc, piecewise_eq_of_mem _ _ _ hr]
    constructor <;> linarith only [lo,ht,hx.2.2 hr.1 hr.2]
  · have hy : t ≤ m ∨ τ < t := by
      by_contra! he
      exact hr he
    rw [arc, piecewise_eq_of_not_mem _ _ _ hr]
    constructor <;> linarith only [hi,ht,hx.2.1 hy]

theorem lower_model (H : Bounds a b A B) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t) (m τ : ℝ) :
    BlockModel m τ ρ A B (addSum (arc a b m τ)) := by
  constructor
  · intro f hf
    have hg := add_fits H hw hf
    have hh := H.left_fits.arc_fits H.right_fits m τ
    exact ⟨hg.1.add hh.1, H.sum_lo hg hh, H.sum_hi hg hh⟩
  · intro f g
    apply Eventually.of_forall
    intro t
    unfold addSum
    congr 1
    ring

/-- Apply this model to the reflected bounds at rank 1−m. -/
theorem upper_model (H : Bounds a b A B) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t) (m τ : ℝ) :
    BlockModel m τ ρ A B (subSum (arc b a m τ)) := by
  constructor
  · intro f hf
    have hg := sub_fits H hw hf
    have hh := H.right_fits.arc_fits H.left_fits m τ
    exact ⟨hh.1.add hg.1, H.sum_lo hh hg, H.sum_hi hh hg⟩
  · intro f g
    apply Eventually.of_forall
    intro t
    unfold subSum
    rw [abs_sub_comm (f t) (g t)]
    congr 1
    ring


private theorem convert_block
    {F : (ℝ → ℝ) → ℝ → ℝ} (hf : f ∈ BlockSet m τ ρ A δ e F)
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hsum : F f = fun t => g t + h t) (hdiff : f = fun t => g t - h t)
    (hmass : ρ^2*T ≤ (∫ t, |f t| ∂μ)^2)
    (hone : ρ*T/16 ≤ (∫ x, |changeQ f x| ∂μ))
    (htwo : ρ^4*T^3/4096 ≤ (∫ x, (changeQ f x)^2 ∂μ)^2) :
    Within m A δ e g h ∧ Large ρ T g h := by
  have hd := hf.2.1
  have hv := hf.2.2
  rw [hsum,hdiff,variance_identity hg hh] at hv
  rw [hdiff] at hd hmass hone htwo
  simp_rw [changeQ_sub hg hh] at hone htwo
  refine ⟨⟨?_,hv⟩,hmass,hone,htwo⟩
  rw [← deficit_score hg hh]
  exact hd

theorem lower_of_window (H : Bounds a b A B) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t)
    (hρ : 0 ≤ ρ) (hT : 0 ≤ T)
    (hwin : Window (BlockSet m τ ρ A δ e (addSum (arc a b m τ))) ρ T) :
    ∃ g, Fits a b g ∧ Within m A δ e g (arc a b m τ) ∧ Large ρ T g (arc a b m τ) := by
  obtain ⟨f,hf,_,hmass,hone,htwo⟩ := hwin.moments hρ hT
  have hg := add_fits H hw hf.1
  have hh := H.left_fits.arc_fits H.right_fits m τ
  exact ⟨_, hg, convert_block hf hg.1 hh.1 rfl
    (by funext t; dsimp; ring) hmass hone htwo⟩

theorem upper_of_window (H : Bounds a b A B) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t)
    (hρ : 0 ≤ ρ) (hT : 0 ≤ T)
    (hwin : Window (BlockSet (1-m) τ ρ A δ e
      (subSum (arc (turn b) (turn a) (1-m) τ))) ρ T) :
    ∃ g, Fits a b g ∧ Within m A δ e g (upperArc a b m τ) ∧
      Large ρ T g (upperArc a b m τ) := by
  obtain ⟨f,hf,_,hmass,hone,htwo⟩ := hwin.moments hρ hT
  have hw' : ∀ᵐ t ∂μ, ρ ≤ turn b t - turn a t :=
    turn_ae (p := fun t => ρ ≤ b t - a t) hw
  let k := arc (turn b) (turn a) (1-m) τ
  let u := fun t => k t - f t
  have hu : Fits (turn a) (turn b) u := sub_fits H.reflect hw' hf.1
  have hk := H.reflect.right_fits.arc_fits H.reflect.left_fits (1-m) τ
  have hg := hu.reflect
  rw [turn_turn, turn_turn] at hg
  have hpair := convert_block hf hk.1 hu.1 rfl
    (show f = fun t => k t - u t from by funext t; unfold u; ring) hmass hone htwo
  refine ⟨turn u, hg, turn_within.mp ?_, turn_large.mp ?_⟩
  · rw [upperArc,turn_turn,turn_turn]
    exact hpair.1
  · rw [upperArc,turn_turn,turn_turn]
    exact hpair.2

theorem scale_nonneg (hmτ : m ≤ τ) (hd : 0 ≤ δ) (he : 0 ≤ e) :
    0 ≤ scaleSq m τ δ e := by
  have hz := sub_nonneg.mpr hmτ
  unfold scaleSq
  split_ifs with ht
  · have hq := sub_pos.mpr ht
    exact le_min (le_min (sq_nonneg _) (by positivity)) (by positivity)
  · exact le_min (sq_nonneg _) (by positivity)

end Canc.Band
