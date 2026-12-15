import Cap
import Association

/-!
# Endpoint estimates for a common envelope

The quadratic estimate uses the two nonnegative covariances with the
residuals. For the bounded endpoint, a uniform upper bound passes to a
summand because the other summand is centered and increasing.
-/

noncomputable section
open MeasureTheory Filter Gram
open scoped InnerProductSpace

namespace Sharp

private theorem residual_inner {f H : E} (hf : Increasing f) (hc : Centered f)
    (hu : Increasing (H-f)) : ‖f‖ ^ 2 ≤ ⟪H,f⟫_ℝ := by
  have hi := assoc (Y := ⇑(H-f)) (U := ⇑f) hu hf
    (int_one _) (int_one _) (int_mul _ _)
  unfold Centered at hc
  rw [hc, mul_zero, ← inner_as_integral, inner_sub_left, real_inner_self_eq_norm_sq] at hi
  exact sub_nonneg.mp hi

/-- The quadratic endpoint holds even when the two variances differ. -/
theorem envelope_two {f g H : E} (hf : Increasing f) (hc : Centered f)
    (hg : Increasing g) (hcg : Centered g)
    (hu : Increasing (H-f)) (hw : Increasing (H-g)) :
    ‖f-g‖ ^ 2 ≤ ‖H‖ ^ 2 := by
  have h := sq_nonneg ‖H - (f + g)‖
  rw [norm_sub_sq_real, inner_add_right, norm_add_sq_real] at h
  rw [norm_sub_sq_real]
  linarith only [h, residual_inner hf hc hu, residual_inner hg hcg hw]

/-- For a fixed rank x, the residual at every earlier rank is bounded
by its value at x. At later ranks use the upper bound on the sum and
monotonicity of f. Integrating the resulting bound gives f(x) ≤ B. -/
theorem component_upper {f H : E} {B : ℝ} (hf : Increasing f)
    (hu : Increasing (H-f)) (hc : Centered (H-f))
    (hB : ∀ᵐ x ∂μ, H x ≤ B) : ∀ᵐ x ∂μ, f x ≤ B := by
  obtain ⟨q, hq, ef⟩ := hf
  obtain ⟨r, hr, eu⟩ := hu
  have es : ∀ᵐ x ∂μ, (H-f) x = H x - f x := Lp.coeFn_sub H f
  filter_upwards [ae_interior, ef, eu, es, hB] with x hx ex ux sx bx
  have h : ∀ᵐ t ∂μ, (H-f) t ≤ B - f x := by
    filter_upwards [ae_interior, ef, eu, es, hB] with t ht et ut st bt
    rcases le_total t x with htx | hxt
    · calc
        (H-f) t ≤ (H-f) x := by rw [ut, ux]; exact hr ht hx htx
        _ ≤ B - f x := by rw [sx]; exact sub_le_sub bx le_rfl
    · rw [st]
      exact sub_le_sub bt (by rw [ex, et]; exact hq hx ht hxt)
  have hi := integral_mono_ae (int_one (H-f)) (integrable_const (B - f x)) h
  have hone : μ.real Set.univ = 1 := by simp [measureReal_def, μ, Real.volume_Ioc]
  unfold Centered at hc
  rw [hc, integral_const, hone, one_smul] at hi
  exact sub_nonneg.mp hi

/-- The bounded endpoint requires a common envelope only on the benchmark side. -/
theorem envelope_infty {f g H : E} {δ B : ℝ} (hf : Increasing f) (hc : Centered f)
    (hg : g ∈ comparison f δ) (hv : ‖g‖ ^ 2 = ‖f‖ ^ 2) (hd : 0 ≤ δ)
    (hH : Centered H) (hu : Increasing (H-f))
    (hB : ∀ᵐ x ∂μ, |H x| ≤ B) : ‖f-g‖ ^ 2 ≤ 2*B*δ :=
  bounded_benchmark hf hc hg hv hd
    (component_upper hf hu (centered_sub hH hc) (hB.mono fun _ hx => (le_abs_self _).trans hx))

end Sharp
