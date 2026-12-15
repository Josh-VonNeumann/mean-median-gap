import ClipReal

/-!
# Integrability of increasing summands on the rank interval

An increasing summand has an absolute value bounded by a constant plus the
absolute value of the sum. The constant is read from interior representatives,
so no boundedness near either endpoint is needed.
-/

noncomputable section
open MeasureTheory Set

namespace Sharp

private theorem moment_iff {p : ℝ} (hp : 0 < p) (f : Gram.E) :
    Integrable (fun x => |f x| ^ p) Gram.μ ↔ MemLp (⇑f) (ENNReal.ofReal p) Gram.μ := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
    integrable_norm_rpow_iff (p := ENNReal.ofReal p)
      (Lp.memLp f).aestronglyMeasurable (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

/-- The p-th absolute moment passes to either increasing component of a sum. -/
theorem part_integrable {p : ℝ} (hp : 2 < p) {f u : Gram.E} (hf : Gram.Increasing f)
    (hu : Gram.Increasing u)
    (hH : Integrable (fun x => |(f + u) x| ^ p) Gram.μ) :
    Integrable (fun x => |f x| ^ p) Gram.μ := by
  have hp' : 0 < p := by linarith
  obtain ⟨q, hq, ef⟩ := hf
  obtain ⟨r, hr, eu⟩ := hu
  have hm : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hsum := ((moment_iff hp' (f + u)).mp hH).norm
  apply (moment_iff hp' f).mpr
  refine (hsum.add (memLp_const (|q (1 / 2)| + |r (1 / 2)|))).mono'
    (Lp.memLp f).aestronglyMeasurable ?_
  filter_upwards [Gram.ae_interior, ef, eu, Lp.coeFn_add f u] with x hx hfx hux hsumx
  change ‖f x‖ ≤ ‖(f + u) x‖ + (|q (1 / 2)| + |r (1 / 2)|)
  change (f + u) x = f x + u x at hsumx
  rw [hsumx, hfx, hux, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₁ := le_abs_self (q x + r x)
  have h₂ := neg_le_abs (q x + r x)
  have h₃ := abs_nonneg (q (1 / 2))
  have h₄ := abs_nonneg (r (1 / 2))
  have h₅ := abs_nonneg (q x + r x)
  rcases le_total x (1 / 2) with h | h
  · exact abs_le.mpr ⟨by linarith [hr hx hm h, le_abs_self (r (1 / 2))],
      by linarith [hq hx hm h, le_abs_self (q (1 / 2))]⟩
  · exact abs_le.mpr ⟨by linarith [hq hm hx h, neg_le_abs (q (1 / 2))],
      by linarith [hr hm hx h, neg_le_abs (r (1 / 2))]⟩

/-- A finite p-th moment on the unit interval implies a finite (p-1)-st moment. -/
theorem power_down {p : ℝ} (hp : 2 < p) {f : Gram.E}
    (hf : Integrable (fun x => |f x| ^ p) Gram.μ) :
    Integrable (fun x => |f x| ^ (p-1)) Gram.μ := by
  apply (moment_iff (by linarith : 0 < p - 1) f).mpr
  exact ((moment_iff (by linarith : 0 < p) f).mp hf).mono_exponent
    (ENNReal.ofReal_le_ofReal (by linarith))

end Sharp
