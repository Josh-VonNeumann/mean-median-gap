import CancPotential

/-!
# Secants of the divided potential

For each fixed s the kernel divided by 1-t is nondecreasing in t.
Consequently every secant increment of the divided potential is
monotone in the input function, including for merely integrable inputs.
-/

noncomputable section
open MeasureTheory Set Gram

namespace Canc

def adj (S : ℝ → ℝ) (t : ℝ) : ℝ := pot S t / (1-t)

variable {S T : ℝ → ℝ} {A B t u : ℝ}

theorem adj_bounds (hA : 0 < A) (hS : Integrable S μ)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    A*t ≤ adj S t ∧ adj S t ≤ B*t := by
  have h := pot_bounds hA hS lo hi (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩)
  exact ⟨(le_div_iff₀ (sub_pos.mpr ht.2)).mpr h.1,
    (div_le_iff₀ (sub_pos.mpr ht.2)).mpr h.2⟩

theorem adj_const (a : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    adj (fun _ => 2*a) t = a*t := by
  rw [adj, pot_const a (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩),
    mul_div_cancel_right₀ _ (sub_pos.mpr ht.2).ne']

private theorem normalized_kernel {s : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (hut : u ≤ t) (hs : s ≤ 1) :
    (min u s - u*s) / (1-u) ≤ (min t s - t*s) / (1-t) := by
  rw [div_le_div_iff₀ (sub_pos.mpr hu.2) (sub_pos.mpr ht.2)]
  rcases le_total s u with hsu | hus
  · rw [min_eq_right hsu, min_eq_right (hsu.trans hut)]
    exact le_of_eq (by ring)
  rw [min_eq_left hus]
  rcases le_total s t with hst | hts
  · rw [min_eq_right hst]
    linarith only [mul_nonneg (sub_nonneg.mpr hus) (sub_nonneg.mpr ht.2.le)]
  · rw [min_eq_left hts]
    linarith only [mul_nonneg (sub_nonneg.mpr hut) (sub_nonneg.mpr hs)]

theorem adj_diff_le (hS : Integrable S μ) (hT : Integrable T μ)
    (hle : ∀ᵐ s ∂μ, S s ≤ T s) (hu : u ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (hut : u ≤ t) :
    adj S t - adj S u ≤ adj T t - adj T u := by
  have int {Y : ℝ → ℝ} {v : ℝ} (hY : Integrable Y μ) (hv : v ∈ Ico (0 : ℝ) 1) :
      Integrable (fun s => (min v s - v*s) * Y s / (1-v)) μ :=
    (pot_integrable hY (show v ∈ Icc (0 : ℝ) 1 from ⟨hv.1, hv.2.le⟩)).div_const _
  unfold adj pot
  simp only [← integral_div]
  rw [← integral_sub (int hS ht) (int hS hu), ← integral_sub (int hT ht) (int hT hu)]
  refine integral_mono_ae ((int hS ht).sub' (int hS hu)) ((int hT ht).sub' (int hT hu)) ?_
  have hunit : ∀ᵐ s ∂μ, s ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hunit, hle] with s hs hST
  simp only [mul_div_right_comm _ (S s), mul_div_right_comm _ (T s), ← sub_mul]
  exact mul_le_mul_of_nonneg_left hST (sub_nonneg.mpr (normalized_kernel hu ht hut hs.2))

theorem adj_lower (_hA : 0 < A) (hS : Integrable S μ) (lo : ∀ᵐ s ∂μ, 2*A ≤ S s)
    (hu : u ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hut : u ≤ t) :
    A*(t-u) ≤ adj S t - adj S u := by
  rw [mul_sub, ← adj_const A ht, ← adj_const A hu]
  exact adj_diff_le (integrable_const _) hS lo hu ht hut

theorem adj_upper (hS : Integrable S μ) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (hu : u ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hut : u ≤ t) :
    adj S t - adj S u ≤ B*(t-u) := by
  rw [mul_sub, ← adj_const B ht, ← adj_const B hu]
  exact adj_diff_le hS (integrable_const _) hi hu ht hut

end Canc
