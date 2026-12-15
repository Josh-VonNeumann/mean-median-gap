import ClipReal
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
The one-sided tail comparison bounds half the squared distance by a
clipped integral. These lemmas also provide the bounded and Hilbert
endpoint estimates without finite support assumptions.
-/
noncomputable section
open MeasureTheory Gram Set Filter
open scoped InnerProductSpace

namespace Sharp

def moment (u : E) (p : ℝ) : ℝ := ∫ x, |u x| ^ p ∂μ
def FiniteMoment (u : E) (p : ℝ) : Prop := Integrable (fun x => |u x| ^ p) μ
def mass (u : E) : ℝ := ∫ x, |u x| ∂μ
def pospow (u : E) (p x : ℝ) := (max (u x) 0) ^ (p-1)
def excess (f : E) (b x : ℝ) := max (f x - b) 0

theorem int_one (f : E) : Integrable (⇑f) μ :=
  (Lp.memLp f).integrable fact_one_le_two_ennreal.elim

theorem int_mul (f g : E) : Integrable (fun x => f x * g x) μ :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

theorem inner_as_integral (f g : E) : ⟪f,g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

theorem centered_sub {H f : E} (hH : Centered H) (hf : Centered f) :
    Centered (H-f) := by
  unfold Centered at *
  rw [← inner_zero_test, inner_sub_right, inner_zero_test, inner_zero_test, hH, hf, sub_zero]

theorem int_excess (f : E) (b : ℝ) : Integrable (excess f b) μ :=
  ((int_one f).sub (integrable_const b)).pos_part

theorem int_clipped (f : E) (b : ℝ) : Integrable (fun x => f x * excess f b x) μ := by
  have h : MemLp (excess f b) 2 μ := by
    refine ((Lp.memLp f).sub (memLp_const b)).mono
      (int_excess f b).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro x
    simp only [Real.norm_eq_abs, Pi.sub_apply, excess]
    exact abs_le.mpr ⟨(neg_nonpos.mpr (abs_nonneg _)).trans (le_max_right _ _),
      max_le (le_abs_self _) (abs_nonneg _)⟩
  exact (Lp.memLp f).integrable_mul h

theorem threshold_le {f : E} {b δ : ℝ} (hc : Centered f)
    (hb : (∫ x, excess f b x ∂μ) = δ) : -b ≤ δ := by
  have h : (∫ x, f x - b ∂μ) ≤ ∫ x, excess f b x ∂μ :=
    integral_mono ((int_one f).sub (integrable_const b)) (int_excess _ _)
      (fun _ => le_max_left _ _)
  have hu : μ.real univ = 1 := by simp [measureReal_def, μ, Real.volume_Ioc]
  unfold Centered at hc
  rwa [integral_sub (int_one f) (integrable_const _), hc, integral_const, hu, one_smul,
    zero_sub, hb] at h

theorem score_le {f g : E} {b δ : ℝ} (hf : Increasing f) (hc : Centered f)
    (hg : g ∈ comparison f δ) (hv : ‖g‖ ^ 2 = ‖f‖ ^ 2)
    (hb : (∫ x, excess f b x ∂μ) = δ) :
    ‖f-g‖ ^ 2 / 2 ≤ ∫ x, f x * excess f b x ∂μ := by
  obtain ⟨he,hq⟩ := prescribed_at_cutoff hf hc hb (‖f‖^2)
  have h := (hq (he.mp ⟨g,hg,hv⟩)).1
    (show ‖f-g‖^2 ∈ Prescribed.scores (comparison f δ) f (‖f‖^2) from ⟨g,hg,hv,rfl⟩)
  unfold loss at h
  unfold excess
  linarith

theorem score_zero {f g : E} (hf : Increasing f) (hc : Centered f)
    (hg : g ∈ comparison f 0) (hv : ‖g‖ ^ 2 = ‖f‖ ^ 2) : ‖f-g‖ ^ 2 ≤ 0 := by
  obtain ⟨_,hq⟩ := prescribed_zero hf hc (‖f‖^2)
  have h := (hq le_rfl).1
    (show ‖f-g‖^2 ∈ Prescribed.scores (comparison f 0) f (‖f‖^2) from ⟨g,hg,hv,rfl⟩)
  simpa only [sub_self] using h

theorem bounded_benchmark {f g : E} {δ B : ℝ} (hf : Increasing f) (hc : Centered f)
    (hg : g ∈ comparison f δ) (hv : ‖g‖ ^ 2 = ‖f‖ ^ 2) (hd : 0 ≤ δ)
    (hu : ∀ᵐ x ∂μ, f x ≤ B) : ‖f-g‖ ^ 2 ≤ 2*B*δ := by
  rcases hd.eq_or_lt with hd | hd
  · subst δ
    simpa using score_zero hf hc hg hv
  obtain ⟨b,hb⟩ := cutoff_exists f hc hd
  change (∫ x, excess f b x ∂μ) = δ at hb
  have hh := score_le hf hc hg hv hb
  have hh' : (∫ x, f x * excess f b x ∂μ) ≤ ∫ x, B * excess f b x ∂μ :=
    integral_mono_ae (int_clipped f b) ((int_excess f b).const_mul B)
      (hu.mono fun _ hx => mul_le_mul_of_nonneg_right hx (le_max_right _ _))
  rw [integral_const_mul, hb] at hh'
  linarith

end Sharp
