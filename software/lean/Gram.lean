import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-!
# Centered upper steps on the unit interval

These vectors live in the actual Lebesgue L² space. We use (0,1] as the
domain, which gives the same integrals as (0,1). The raw upper indicator is
`tail`. Its centered version is `k`. Testing against `k` evaluates the upper
integrated quantile after centering. The Gram formula holds also at 0 and 1.
-/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace Gram

/-- Lebesgue probability on the unit interval. -/
abbrev μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

/-- The real inner product space used throughout this module. -/
abbrev E := Lp ℝ 2 μ

/-- Indicator of ranks strictly larger than t. -/
def tail (t : ℝ) : E :=
  indicatorConstLp 2 (measurableSet_Ioc (a := t) (b := (1 : ℝ)))
    (measure_ne_top μ _) (1 : ℝ)

/-- The centered upper step for t in [0,1]. -/
def k (t : ℝ) : E := tail t - (1 - t) • tail 0

theorem inner_tail_test (t : ℝ) (f : E) :
    ⟪tail t, f⟫_ℝ = ∫ x in Ioc t 1, f x ∂μ :=
  L2.inner_indicatorConstLp_one _ _ _

theorem inner_zero_test (f : E) : ⟪tail 0, f⟫_ℝ = ∫ x, f x ∂μ := by
  rw [inner_tail_test]
  exact setIntegral_eq_integral_of_ae_compl_eq_zero
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx hn => (hn hx).elim)

/-- A centered upper step evaluates the integral of f over the upper
tail, with the contribution of the mean removed. -/
theorem inner_k_test (t : ℝ) (f : E) :
    ⟪k t, f⟫_ℝ = (∫ x in Ioc t 1, f x ∂μ) - (1 - t) * ∫ x, f x ∂μ := by
  rw [k, inner_sub_left, real_inner_smul_left, inner_tail_test, inner_zero_test]

theorem inner_tail (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ⟪tail x, tail y⟫_ℝ = 1 - y := by
  rw [real_inner_comm, inner_tail_test]
  have cone : ∀ᵐ t ∂μ, t ∈ Ioc x 1 → tail x t = 1 := indicatorConstLp_coeFn_mem
  calc
    _ = ∫ _t in Ioc y 1, (1 : ℝ) ∂μ :=
      setIntegral_congr_ae measurableSet_Ioc
        (cone.mono fun _ ht hmem => ht (Ioc_subset_Ioc_left hxy hmem))
    _ = 1 - y := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        Measure.restrict_apply measurableSet_Ioc,
        inter_eq_self_of_subset_left (Ioc_subset_Ioc_left (hx.trans hxy)),
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hy)]

/-- The step has mean zero throughout the closed parameter interval. -/
theorem mean_zero (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∫ x, k t x ∂μ) = 0 := by
  rw [← inner_zero_test, k, inner_sub_right, real_inner_smul_right,
    inner_tail 0 t le_rfl ht ht', inner_tail 0 0 le_rfl le_rfl zero_le_one]
  ring

/-- Gram identity on ordered ranks, including the endpoints. -/
theorem inner_k (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ⟪k x, k y⟫_ℝ = x * (1 - y) := by
  have h0 : ⟪tail 0, k y⟫_ℝ = 0 := by
    rw [inner_zero_test, mean_zero y (hx.trans hxy) hy]
  rw [k, inner_sub_left, real_inner_smul_left, h0, k, inner_sub_right,
    real_inner_smul_right, real_inner_comm (tail 0) (tail x),
    inner_tail x y hx hxy hy, inner_tail 0 x le_rfl hx (hxy.trans hy)]
  ring

end Gram
