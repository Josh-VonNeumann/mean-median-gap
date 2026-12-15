import Gram
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Existence of a clipping height for every positive tolerance, including
unbounded centered square-integrable benchmarks. -/

open Filter MeasureTheory Set Topology
noncomputable section
namespace Gram

theorem cutoff_exists (f : E) (hc : (∫ x, f x ∂μ) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ, (∫ x, max (f x - b) 0 ∂μ) = δ := by
  have hi : Integrable (⇑f) μ := (Lp.memLp f).integrable (by norm_num)
  let F (b x : ℝ) := max (f x - b) 0
  let G (b : ℝ) := ∫ x, F b x ∂μ
  have hFi (b : ℝ) : Integrable (F b) μ :=
    (hi.sub (integrable_const b)).pos_part
  have hbound (t : ℝ) (ht : -δ ≤ t) : ∀ᵐ x ∂μ, ‖F t x‖ ≤ F (-δ) x := by
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F t x from le_max_right _ _)]
    exact max_le_max (sub_le_sub_left ht _) le_rfl
  have hl : δ ≤ G (-δ) := by
    have ha : (∫ x, f x - (-δ) ∂μ) ≤ G (-δ) := integral_mono
      (hi.sub (integrable_const (-δ))) (hFi _) (fun _ => le_max_left _ _)
    have hu : μ.real univ = 1 := by
      simp [measureReal_def, μ, Real.volume_Ioc]
    rw [integral_sub hi (integrable_const _), hc, integral_const, hu, one_smul,
        zero_sub, neg_neg] at ha
    exact ha
  have hz : Tendsto (fun n : ℕ => G n) atTop (𝓝 0) := by
    have hl' : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => F n x) atTop (𝓝 (0 : ℝ)) := by
      apply Eventually.of_forall
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn
      exact (max_eq_right (sub_nonpos.mpr hn)).symm
    have h := tendsto_integral_of_dominated_convergence
      (μ := μ) (F := fun n : ℕ => F n) (f := fun _ => (0 : ℝ)) (F (-δ))
      (fun n => (hFi _).aestronglyMeasurable) (hFi _)
      (fun n => hbound _ ((neg_nonpos.mpr hδ.le).trans (Nat.cast_nonneg _))) hl'
    simpa only [integral_zero] using h
  obtain ⟨n, hn⟩ := (hz.eventually (gt_mem_nhds hδ)).exists
  have hg : ContinuousOn G (Icc (-δ) n) := by
    intro b _
    apply continuousWithinAt_of_dominated (F := F) (bound := F (-δ))
    · exact Eventually.of_forall fun t => (hFi t).aestronglyMeasurable
    · exact eventually_mem_nhdsWithin.mono fun t ht => hbound t ht.1
    · exact hFi _
    · exact Eventually.of_forall fun x =>
        (continuous_const.sub continuous_id').max continuous_const |>.continuousWithinAt
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc'
    ((neg_nonpos.mpr hδ.le).trans (Nat.cast_nonneg n)) hg (show δ ∈ Icc _ _ from ⟨hn.le, hl⟩)
  exact ⟨b,hb⟩

end Gram
