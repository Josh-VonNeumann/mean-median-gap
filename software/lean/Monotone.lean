import Gram
import RankCone
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Module

/-!
# Increasing quantiles in the closed cone of centered upper steps

We approximate function *values* by a finite signed grid of levels. A
monotone function crosses any given level at a single rank up to null sets.
This gives positive combinations of upper steps after centering. The
approximation is dominated by the original absolute value, so it works
for unbounded square-integrable quantiles too.
-/

noncomputable section
open MeasureTheory Filter Topology Set RankCone
open scoped InnerProductSpace

namespace Gram

theorem inc_mean_zero {f : E} (hf : Inc k f) : (∫ x, f x ∂μ) = 0 := by
  rw [← inner_zero_test]
  induction hf with
  | step x hx hx' => rw [inner_zero_test, mean_zero x hx hx']
  | sum _ _ ha hb => rw [inner_add_right, ha, hb, zero_add]
  | scale a _ _ ha => rw [real_inner_smul_right, ha, mul_zero]
  | @lim u f _ hu ih =>
    have ht : Tendsto (fun n => ⟪tail 0, u n⟫_ℝ) atTop (𝓝 0) := by
      simp only [ih]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_const_nhds.inner hu) ht

private theorem ae_ne_rank (t : ℝ) : ∀ᵐ x ∂μ, x ≠ t := by
  rw [ae_iff]
  simp

theorem ae_interior : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := by
  have hr : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hr, ae_ne_rank 1] with x hx hne
  exact ⟨hx.1, hx.2.lt_of_ne hne⟩

/-- An upper set of ranks is an upper interval modulo a null set. -/
theorem crossing (P : ℝ → Prop)
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, x ≤ y → P x → P y) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂μ, P x ↔ t < x := by
  let S := {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ P x}
  by_cases hne : S.Nonempty
  · have hb : BddBelow S := ⟨0, fun _ hx => hx.1.1.le⟩
    refine ⟨sInf S, ⟨le_csInf hne (fun _ hx => hx.1.1.le), ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := hne
      exact (csInf_le hb hx).trans hx.1.2.le
    · filter_upwards [ae_interior, ae_ne_rank (sInf S)] with x hx hne'
      constructor
      · exact fun hx' => (csInf_le hb (show x ∈ S from ⟨hx, hx'⟩)).lt_of_ne (Ne.symm hne')
      · intro h
        obtain ⟨y, hy, hlt⟩ := exists_lt_of_csInf_lt hne h
        exact hp y hy.1 x hx hlt.le hy.2
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    filter_upwards [ae_interior] with x hx
    exact ⟨fun hp' => (hne ⟨x, hx, hp'⟩).elim, fun h => (not_lt.mpr hx.2.le h).elim⟩

private def center (f : E) := f - ⟪tail 0, f⟫_ℝ • tail 0

private theorem tail_value (a : ℝ) :
    ∀ᵐ x ∂μ, tail a x = if a < x then 1 else 0 := by
  have hi : ⇑(tail a) =ᵐ[μ] (Ioc a 1).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [ae_interior, hi] with x hx hx'
  simp [hx', Set.indicator, hx.2.le]

private def posGrid (δ y : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => posGrid δ y n + (if ((n : ℝ) + 1) * δ < y then δ else 0)

private def grid (δ y : ℝ) (n : ℕ) := posGrid δ y n - posGrid δ (-y) n

private theorem range_pos {δ y : ℝ} (hd : 0 ≤ δ) (n : ℕ) :
    0 ≤ posGrid δ y n ∧ posGrid δ y n ≤ max y 0 ∧
    posGrid δ y n ≤ (n : ℝ) * δ ∧
    (posGrid δ y n = (n : ℝ) * δ ∨ y ≤ posGrid δ y n + δ) := by
  induction n with
  | zero =>
    simp only [posGrid, Nat.cast_zero, zero_mul]
    exact ⟨le_rfl, le_max_right _ _, le_rfl, Or.inl trivial⟩
  | succ n ih =>
    rw [posGrid, Nat.cast_succ]
    have hr := ih.2.2.1
    split
    · rename_i hy
      have he : posGrid δ y n = (n : ℝ) * δ := ih.2.2.2.resolve_right (by linarith)
      refine ⟨add_nonneg ih.1 hd, ?_, by linarith, Or.inl ?_⟩
      · exact le_trans (by linarith : posGrid δ y n + δ ≤ y) (le_max_left _ _)
      · linarith
    · rename_i hy
      rw [add_zero]
      refine ⟨ih.1, ih.2.1, by linarith, Or.inr ?_⟩
      rcases ih.2.2.2 with h | h
      · linarith
      · exact h

private def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private def steps (n : ℕ) : ℕ := (n + 1) ^ 2

private theorem pos_limit (y : ℝ) :
    Tendsto (fun n => posGrid (mesh n) y (steps n)) atTop (𝓝 (max y 0)) := by
  have ht : Tendsto (fun n => max y 0 - mesh n) atTop (𝓝 (max y 0)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := max y 0)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max y 0))]
      with n hn
    have hd : 0 ≤ mesh n := by unfold mesh; positivity
    have hl := range_pos (y := y) hd (steps n)
    have he : (steps n : ℝ) * mesh n = (n : ℝ) + 1 := by
      unfold steps mesh
      push_cast
      have h : 0 < (n : ℝ) + 1 := by positivity
      field_simp
      ring
    rcases hl.2.2.2 with h | h
    · change max y 0 ≤ (n : ℝ) at hn
      linarith
    · exact sub_le_iff_le_add.mpr (max_le h (add_nonneg hl.1 hd))
  · exact Eventually.of_forall fun n =>
      (range_pos (y := y) (δ := mesh n) (by unfold mesh; positivity) (steps n)).2.1

private theorem grid_limit (y : ℝ) :
    Tendsto (fun n => grid (mesh n) y (steps n)) atTop (𝓝 y) := by
  have h : max y 0 - max (-y) 0 = y := by
    rcases le_total 0 y with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  simpa only [h] using (pos_limit y).sub (pos_limit (-y))

private theorem grid_bound {δ : ℝ} (hd : 0 ≤ δ) (y : ℝ) (n : ℕ) :
    (grid δ y n - y) ^ 2 ≤ y ^ 2 := by
  obtain ⟨h₁, h₂, _⟩ := range_pos (y := y) hd n
  obtain ⟨h₃, h₄, _⟩ := range_pos (y := -y) hd n
  unfold grid
  rcases le_total 0 y with h | h
  · rw [max_eq_left h] at h₂
    rw [max_eq_right (neg_nonpos.mpr h)] at h₄
    rw [h₄.antisymm h₃, sub_zero]
    nlinarith
  · rw [max_eq_right h] at h₂
    rw [max_eq_left (neg_nonneg.mpr h)] at h₄
    rw [h₂.antisymm h₁, zero_sub]
    nlinarith

private theorem center_next (u : E) (δ a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    center (u + δ • (tail a + tail b - tail 0)) = center u + δ • (k a + k b) := by
  simp only [center, k, inner_add_right, real_inner_smul_right, inner_sub_right,
    inner_tail 0 a le_rfl ha.1 ha.2, inner_tail 0 b le_rfl hb.1 hb.2,
    inner_tail 0 0 le_rfl le_rfl zero_le_one]
  module

private theorem exists_grid {q : ℝ → ℝ} (hm : MonotoneOn q (Ioo 0 1))
    {δ : ℝ} (hd : 0 ≤ δ) (n : ℕ) :
    ∃ u : E, Inc k (center u) ∧ ∀ᵐ x ∂μ, u x = grid δ (q x) n := by
  induction n with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · simpa [center] using (Inc.scale 0 le_rfl (Inc.step (k := k) 0 le_rfl zero_le_one))
    · filter_upwards [Lp.coeFn_zero (E := ℝ) (μ := μ) (p := 2)] with x hx
      exact hx.trans (by simp [grid, posGrid])
  | succ n ih =>
    obtain ⟨u, hu, hv⟩ := ih
    let c := ((n : ℝ) + 1) * δ
    obtain ⟨a, ha, ha'⟩ := crossing (fun x => c < q x)
      (fun _ hx _ hy hxy h => h.trans_le (hm hx hy hxy))
    obtain ⟨b, hb, hb'⟩ := crossing (fun x => ¬ c < -q x)
      (fun _ hx _ hy hxy h h' => h (h'.trans_le (neg_le_neg (hm hx hy hxy))))
    refine ⟨u + δ • (tail a + tail b - tail 0), ?_, ?_⟩
    · rw [center_next _ _ _ _ ha hb]
      exact .sum hu (.scale δ hd (.sum (.step _ ha.1 ha.2) (.step _ hb.1 hb.2)))
    · filter_upwards [hv, ha', hb', tail_value a, tail_value b, tail_value 0, ae_interior,
        Lp.coeFn_add u (δ • (tail a + tail b - tail 0)),
        Lp.coeFn_smul δ (tail a + tail b - tail 0),
        Lp.coeFn_sub (tail a + tail b) (tail 0),
        Lp.coeFn_add (tail a) (tail b)] with x hu' h₁ h₂ h₃ h₄ h₅ hx he he' hg hg'
      simp only [he, Pi.add_apply, hu', he', Pi.smul_apply, smul_eq_mul, hg,
        Pi.sub_apply, hg', h₃, h₄, h₅, if_pos hx.1, ← h₁, ← h₂, grid, posGrid, c]
      split_ifs <;> ring

private theorem sq_norm (u : E) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem approx_tendsto {u : ℕ → E} {f : E}
    (h : ∀ n, ∀ᵐ x ∂μ, u n x = grid (mesh n) (f x) (steps n)) :
    Tendsto u atTop (𝓝 f) := by
  have hh : ∀ n, ∀ᵐ x ∂μ, (u n - f) x = grid (mesh n) (f x) (steps n) - f x := by
    intro n
    filter_upwards [Lp.coeFn_sub (u n) f, h n] with x hx hx'
    exact hx.trans (congrArg (fun t : ℝ => t - f x) hx')
  have hl : Tendsto (fun n => ∫ x, ((u n - f) x) ^ 2 ∂μ) atTop
      (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (f x) ^ 2)
      (fun n => (Lp.memLp (u n - f)).integrable_sq.aestronglyMeasurable)
      (Lp.memLp f).integrable_sq ?_ ?_
    · intro n
      filter_upwards [hh n] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hx]
      exact grid_bound (by unfold mesh; positivity) _ _
    · filter_upwards [ae_all_iff.mpr hh] with x hx
      simp_rw [hx]
      simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using
        ((grid_limit (f x)).sub (tendsto_const_nhds (x := f x))).pow 2
  simp only [← sq_norm, integral_zero] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hl.sqrt

/-- Any centered L² vector with a nondecreasing representative on (0,1)
is a limit of positive combinations of the centered rank steps. No bound
on the representative or its increments is required. -/
theorem inc_of_monotone {f : E} {q : ℝ → ℝ} (hm : MonotoneOn q (Ioo 0 1))
    (hr : ⇑f =ᵐ[μ] q) (hc : (∫ x, f x ∂μ) = 0) : Inc k f := by
  choose u hu hu' using (fun n : ℕ =>
    exists_grid hm (δ := mesh n) (by unfold mesh; positivity) (steps n))
  have ht : Tendsto u atTop (𝓝 f) := by
    apply approx_tendsto
    intro n
    filter_upwards [hu' n, hr] with x hx he
    rw [he]
    exact hx
  refine .lim hu ?_
  have hj : Tendsto (fun n => center (u n)) atTop (𝓝 (center f)) :=
    ht.sub (((tendsto_const_nhds (x := tail 0)).inner ht).smul tendsto_const_nhds)
  have he : center f = f := by rw [center, inner_zero_test, hc, zero_smul, sub_zero]
  exact he ▸ hj

end Gram
