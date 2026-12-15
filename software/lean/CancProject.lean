import Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A test function vanishing at three ranks

Subtract a multiple of the variance potential so the residual vanishes at
the switching rank as well as at the two endpoints. The bound is uniform
even if two of those ranks coincide.
-/
noncomputable section
open MeasureTheory Set Gram

namespace Canc

def near (τ t : ℝ) := min t (min |t-τ| (1-t))

def error (τ : ℝ) (f : ℝ → ℝ) := ∫ t, near τ t * |f t| ∂μ

private theorem ranks : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ⟨ht.1.le,ht.2⟩

theorem near_integrable {f : ℝ → ℝ} (hf : Integrable f μ) (τ : ℝ) :
    Integrable (fun t => near τ t * |f t|) μ := by
  have hc : Continuous (near τ) := continuous_id.min
    ((continuous_id.sub continuous_const).abs.min (continuous_const.sub continuous_id))
  refine hf.abs.bdd_mul' (c := 1) hc.aestronglyMeasurable ?_
  filter_upwards [ranks] with t ht
  have h : 0 ≤ near τ t := le_min ht.1 (le_min (abs_nonneg _) (sub_nonneg.mpr ht.2))
  rw [Real.norm_eq_abs, abs_of_nonneg h]
  exact le_trans (min_le_left _ _) ht.2

theorem test_integrable {f T : ℝ → ℝ} {C : ℝ} (hf : Integrable f μ)
    (hC : 0 ≤ C) (hz : T 0 = 0)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, |T t-T s| ≤ C*|t-s|) :
    Integrable (fun t => T t * f t) μ := by
  have h : LipschitzOnWith ⟨C,hC⟩ T (Icc (0:ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht s hs
    rw [Real.dist_eq, Real.dist_eq]
    exact hl t ht s hs
  refine hf.bdd_mul' (c := C)
    ((h.continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ranks] with t ht
  have a := hl t ht 0 ⟨le_rfl, zero_le_one⟩
  rw [hz, sub_zero, sub_zero, abs_of_nonneg ht.1] at a
  rw [Real.norm_eq_abs]
  exact a.trans (mul_le_of_le_one_right hC ht.2)

theorem project_test {f D V : ℝ → ℝ} {A B τ e : ℝ}
    (hf : Integrable f μ) (hA : 0 < A) (hB : 0 ≤ B) (ht : τ ∈ Icc (0:ℝ) 1)
    (dz : D 0 = 0) (do' : D 1 = 0) (vz : V 0 = 0) (vo : V 1 = 0)
    (dl : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, |D t-D s| ≤ 2*|t-s|)
    (vl : ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, |V t-V s| ≤ B*|t-s|)
    (db : |D τ| ≤ 2*τ*(1-τ)) (vb : A*τ*(1-τ) ≤ V τ)
    (hv : |∫ t, V t * f t ∂μ| ≤ A * e) :
    |∫ t, D t * f t ∂μ| ≤ (2+2*B/A) * error τ f + 2*e := by
  have idf := test_integrable hf (by norm_num : (0:ℝ) ≤ 2) dz dl
  have ivf := test_integrable hf hB vz vl
  have vn : 0 ≤ V τ :=
    le_trans (mul_nonneg (mul_nonneg hA.le ht.1) (sub_nonneg.mpr ht.2)) vb
  have aux : |D τ| * A ≤ 2 * V τ := by nlinarith [mul_le_mul_of_nonneg_right db hA.le]
  obtain ⟨c, hc, heq⟩ : ∃ c : ℝ, |c| ≤ 2/A ∧ D τ = c * V τ := by
    rcases vn.eq_or_lt with ha|ha
    · refine ⟨0, by rw [abs_zero]; positivity, ?_⟩
      rw [zero_mul]
      apply abs_eq_zero.mp
      exact le_antisymm (le_of_mul_le_mul_right (by rw [zero_mul]; linarith) hA)
        (abs_nonneg _)
    · refine ⟨D τ / V τ, ?_, (div_mul_cancel₀ _ ha.ne').symm⟩
      rw [abs_div, abs_of_pos ha]
      exact (div_le_div_iff₀ ha hA).mpr aux
  have b : |c| * B ≤ 2*B/A := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hc hB
  let R := fun t => D t - c * V t
  have lip (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      |R t - R s| ≤ (2+2*B/A) * |t-s| := by
    have eqn : R t - R s = (D t-D s) - c * (V t-V s) := by unfold R; ring
    rw [eqn, add_mul]
    refine (abs_sub _ _).trans (add_le_add (dl t h s hs) ?_)
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (vl t h s hs) (abs_nonneg _))
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right b (abs_nonneg _))
  have hr (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
      |R t| ≤ (2+2*B/A)*near τ t := by
    have l := lip t h 0 ⟨le_rfl,zero_le_one⟩
    have m := lip t h τ ht
    have r := lip t h 1 ⟨zero_le_one,le_rfl⟩
    have z0 : R 0 = 0 := by simp [R,dz,vz]
    have z1 : R 1 = 0 := by simp [R,do',vo]
    have zt : R τ = 0 := sub_eq_zero.mpr heq
    rw [z0, sub_zero, sub_zero, abs_of_nonneg h.1] at l
    rw [z1, sub_zero, abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr h.2)] at r
    rw [zt, sub_zero] at m
    unfold near
    rcases min_choice t (min |t-τ| (1-t)) with h'|h'
    · rw [h']; exact l
    · rw [h']
      rcases min_choice |t-τ| (1-t) with h''|h''
      · rw [h'']; exact m
      · rw [h'']; exact r
  have ir : Integrable (fun t => D t * f t - c * (V t * f t)) μ :=
    idf.sub (ivf.const_mul c)
  have hi : |(∫ t, D t * f t ∂μ) - c * (∫ t, V t * f t ∂μ)| ≤
      (2+2*B/A) * error τ f := by
    unfold error
    rw [← integral_const_mul, ← integral_sub idf (ivf.const_mul c), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans
      (integral_mono_ae ir.abs ((near_integrable hf τ).const_mul _) ?_)
    filter_upwards [ranks] with t h
    change |D t * f t - c * (V t * f t)| ≤ _ * (near τ t * |f t|)
    rw [← mul_assoc c, ← sub_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr t h) (abs_nonneg _)
  have hc' : |c * (∫ t, V t * f t ∂μ)| ≤ 2 * e := by
    rw [abs_mul]
    refine (mul_le_mul hc hv (abs_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring
  have aux' (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa using abs_add_le (x-y) y
  exact (aux' _ _).trans (add_le_add hi hc')

end Canc
