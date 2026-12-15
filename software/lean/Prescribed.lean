import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# A sharp quadratic comparison at prescribed squared norm

The argument takes place in a real inner product space. In the application,
`C` is the set of centered quantiles satisfying the tail comparison, before
fixing their squared norm. The clipped quantile `h` minimizes both linear tests.
The unit rays are produced by symmetric tail steps. Only convergence against
the single test `f` is required here.

This module proves the abstract implication from those hypotheses. The
measure-theoretic construction of the clipped quantile and the rays belongs
to the manuscript.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Prescribed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared distances attainable at a prescribed squared norm. -/
def scores (C : Set E) (f : E) (v : ℝ) : Set ℝ :=
  {s | ∃ g ∈ C, ‖g‖ ^ 2 = v ∧ ‖f - g‖ ^ 2 = s}

/-- Two supporting inequalities and a sequence of admissible unit directions. -/
structure Data (C : Set E) (f h : E) (z : ℕ → E) : Prop where
  support_f : ∀ g ∈ C, ⟪f, h⟫_ℝ ≤ ⟪f, g⟫_ℝ
  support_h : ∀ g ∈ C, ⟪h, h⟫_ℝ ≤ ⟪h, g⟫_ℝ
  unit : ∀ n, ‖z n‖ = 1
  ray : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → h + t • z n ∈ C
  vanish : Tendsto (fun n => ⟪f, z n⟫_ℝ) atTop (𝓝 0)

variable {C : Set E} {f h : E} {z : ℕ → E} {v A : ℝ}

/-- The nonnegative root of the quadratic equation along a unit ray. -/
def step (h u : E) (v : ℝ) : ℝ :=
  Real.sqrt (⟪h, u⟫_ℝ ^ 2 + (v - ‖h‖ ^ 2)) - ⟪h, u⟫_ℝ

/-- The root places the point exactly on the target sphere. Its size is
bounded uniformly in the direction, including when the radius is minimal. -/
theorem step_spec {u : E} (hu : ‖u‖ = 1) (hb : 0 ≤ ⟪h, u⟫_ℝ) (hv : ‖h‖ ^ 2 ≤ v) :
    0 ≤ step h u v ∧ step h u v ≤ Real.sqrt (v - ‖h‖ ^ 2) ∧
    ‖h + step h u v • u‖ ^ 2 = v := by
  have hd := sub_nonneg.mpr hv
  have ht : 0 ≤ step h u v := by
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hd))
  have he : (step h u v + ⟪h, u⟫_ℝ) ^ 2 = ⟪h, u⟫_ℝ ^ 2 + (v - ‖h‖ ^ 2) := by
    rw [step, sub_add_cancel, Real.sq_sqrt (add_nonneg (sq_nonneg _) hd)]
  refine ⟨ht, Real.le_sqrt_of_sq_le ?_, ?_⟩
  · nlinarith only [he, mul_nonneg ht hb]
  · rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hu, Real.norm_eq_abs,
      abs_of_nonneg ht, mul_one]
    nlinarith only [he]

namespace Data

variable (d : Data C f h z)
include d

theorem mem : h ∈ C := by
  simpa using d.ray 0 0 le_rfl

/-- Support at h gives a quantitative lower bound on squared norm. -/
theorem norm_gap {g : E} (hg : g ∈ C) : ‖h - g‖ ^ 2 ≤ ‖g‖ ^ 2 - ‖h‖ ^ 2 := by
  have hs := d.support_h g hg
  rw [real_inner_self_eq_norm_sq] at hs
  rw [norm_sub_sq_real]
  linarith only [hs]

theorem direction (n : ℕ) : 0 ≤ ⟪h, z n⟫_ℝ ∧ 0 ≤ ⟪f, z n⟫_ℝ := by
  have hg := d.ray n 1 zero_le_one
  rw [one_smul] at hg
  constructor
  · have hu := d.support_h _ hg
    rw [inner_add_right] at hu
    exact (le_add_iff_nonneg_right _).mp hu
  · have hu := d.support_f _ hg
    rw [inner_add_right] at hu
    exact (le_add_iff_nonneg_right _).mp hu

/-- Feasibility of the exact constraint, in both directions. -/
theorem feasible_iff : (∃ g ∈ C, ‖g‖ ^ 2 = v) ↔ ‖h‖ ^ 2 ≤ v := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact sub_nonneg.mp ((sq_nonneg _).trans (d.norm_gap hg))
  · intro hv
    obtain ⟨ht, _, he⟩ := step_spec (d.unit 0) (d.direction 0).1 hv
    exact ⟨_, d.ray 0 _ ht, he⟩

/-- A point on the exact sphere with explicit control of the shortfall
in squared distance. This works separately for every direction. -/
theorem approximate (ha : ⟪f, h⟫_ℝ = ‖f‖ ^ 2 - A) (hv : ‖h‖ ^ 2 ≤ v) (n : ℕ) :
    ∃ s ∈ scores C f v, v - ‖f‖ ^ 2 + 2 * A -
        2 * Real.sqrt (v - ‖h‖ ^ 2) * ⟪f, z n⟫_ℝ ≤ s := by
  obtain ⟨ht, ht', he⟩ := step_spec (d.unit n) (d.direction n).1 hv
  refine ⟨_, ⟨_, d.ray n _ ht, he, rfl⟩, ?_⟩
  rw [norm_sub_sq_real, he, inner_add_right, real_inner_smul_right, ha]
  linarith only [mul_le_mul_of_nonneg_right ht' (d.direction n).2]

/-- Exact least upper bound, without any assumption of attainment. -/
theorem sharp (ha : ⟪f, h⟫_ℝ = ‖f‖ ^ 2 - A) (hv : ‖h‖ ^ 2 ≤ v) :
    IsLUB (scores C f v) (v - ‖f‖ ^ 2 + 2 * A) := by
  constructor
  · rintro s ⟨g, hg, he, rfl⟩
    rw [norm_sub_sq_real, he]
    linarith only [d.support_f g hg, ha]
  · intro b hb
    have hlim : Tendsto (fun n => v - ‖f‖ ^ 2 + 2 * A -
        2 * Real.sqrt (v - ‖h‖ ^ 2) * ⟪f, z n⟫_ℝ) atTop (𝓝 (v - ‖f‖ ^ 2 + 2 * A)) := by
      simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := v - ‖f‖ ^ 2 + 2 * A)).sub
          ((tendsto_const_nhds (x := 2 * Real.sqrt (v - ‖h‖ ^ 2))).mul d.vanish)
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    obtain ⟨s, hs, hle⟩ := d.approximate ha hv n
    exact hle.trans (hb hs)

/-- The numerical supremum follows on every feasible level. -/
theorem supremum (ha : ⟪f, h⟫_ℝ = ‖f‖ ^ 2 - A) (hv : ‖h‖ ^ 2 ≤ v) :
    sSup (scores C f v) = v - ‖f‖ ^ 2 + 2 * A := by
  obtain ⟨g, hg, he⟩ := d.feasible_iff.mpr hv
  exact (d.sharp ha hv).csSup_eq ⟨_, g, hg, he, rfl⟩

/-- When the supporting functional exposes only h, the sharp value is
attained exactly at the minimum squared norm. -/
theorem attained_iff (ha : ⟪f, h⟫_ℝ = ‖f‖ ^ 2 - A)
    (unique : ∀ g ∈ C, ⟪f, g⟫_ℝ = ⟪f, h⟫_ℝ → g = h) :
    v - ‖f‖ ^ 2 + 2 * A ∈ scores C f v ↔ v = ‖h‖ ^ 2 := by
  constructor
  · rintro ⟨g, hg, he, hs⟩
    rw [norm_sub_sq_real, he] at hs
    have hgh : g = h := unique g hg (by linarith only [ha, hs])
    rw [← hgh, he]
  · rintro rfl
    refine ⟨h, d.mem, rfl, ?_⟩
    rw [norm_sub_sq_real, ha]
    ring

end Data
end Prescribed
