import Transport
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Monge inequality for all real power costs on the line

The two aligned differences lie between the crossed differences.
They are obtained with interchanged convex weights. Addition of the
two convexity bounds eliminates these weights, including at p = 1.
-/
noncomputable section
open Set
namespace RankOT

private theorem power_combine {p α β : ℝ} (hp : 1 ≤ p)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β = 1) (u v : ℝ) :
    |α*u + β*v|^p ≤ α*|u|^p + β*|v|^p := by
  have h : |α*u + β*v| ≤ α*|u| + β*|v| := by
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using
      abs_add_le (α*u) (β*v)
  refine (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hp)).trans ?_
  have h₁ : |u| ∈ Ici (0:ℝ) := abs_nonneg u
  have h₂ : |v| ∈ Ici (0:ℝ) := abs_nonneg v
  simpa only [smul_eq_mul] using (convexOn_rpow hp).2 h₁ h₂ ha hb he

/-- The cost of aligned pairs does not exceed the cost after interchanging
two partners. The order p may be any real number at least one. -/
theorem power_monge {p : ℝ} (hp : 1 ≤ p) :
    ∀ x x' y y' : ℝ, x ≤ x' → y ≤ y' →
    |x'-y'|^p - |x-y'|^p ≤ |x'-y|^p - |x-y|^p := by
  intro x x' y y' hx hy
  rcases hx.eq_or_lt with h|h
  · rw [h,sub_self,sub_self]
  let D := (x'-x)+(y'-y)
  have hD : 0 < D := add_pos_of_pos_of_nonneg (sub_pos.mpr h) (sub_nonneg.mpr hy)
  let α := (x'-x)/D
  let β := (y'-y)/D
  have ha : 0 ≤ α := div_nonneg (sub_nonneg.mpr h.le) hD.le
  have hb : 0 ≤ β := div_nonneg (sub_nonneg.mpr hy) hD.le
  have he : α+β = 1 := by
    unfold α β
    rw [← add_div]
    exact div_self hD.ne'
  have ht : α*(x'-y) + β*(x-y') = x'-y' := by
    unfold α β
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hD.ne']
    unfold D
    ring
  have hs : β*(x'-y) + α*(x-y') = x-y := by
    unfold α β
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hD.ne']
    unfold D
    ring
  have h₁ := power_combine hp ha hb he (x'-y) (x-y')
  have h₂ := power_combine hp hb ha (by rw [add_comm]; exact he) (x'-y) (x-y')
  rw [ht] at h₁
  rw [hs] at h₂
  linarith only [h₁,h₂,congrArg (fun t : ℝ => t*|x'-y|^p) he,
    congrArg (fun t : ℝ => t*|x-y'|^p) he]

end RankOT
