import CancDual
import CancFubini
import CancPotential
import CancProject

/-!
# Uniform cancellation for the primitive of a slope discrepancy

The variance potential and the primitive are Lebesgue integrals. The result
holds even when the switching rank coincides with an endpoint. Its proof
first takes the sign of the primitive, then corrects the resulting test by
a multiple of the potential. There is no hypothesis about the distance
between the zeros.
-/
noncomputable section
open MeasureTheory Gram Set
namespace Canc

theorem cancellation {f S : ℝ → ℝ} {A B e τ : ℝ}
    (hf : Integrable f μ) (hS : Integrable S μ)
    (hA : 0 < A) (hB : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ S s) (hi : ∀ᵐ s ∂μ, S s ≤ 2*B)
    (ht : τ ∈ Icc (0:ℝ) 1)
    (hv : |∫ t, pot S t * f t ∂μ| ≤ A * e) :
    (∫ x, |changeQ f x| ∂μ) ≤ (2 + 2*B/A) * error τ f + 2*e := by
  obtain ⟨u, hu, hb, heq⟩ := changeQ_dual hf
  rw [heq]
  refine (le_abs_self _).trans ?_
  exact project_test (D := dual u) (V := pot S) hf hA (hA.le.trans hB) ht
    (dual_zero u) (dual_one u) (pot_zero S) (pot_one S)
    (fun _ hx _ hy => dual_lip hu hb hx hy)
    (fun _ hx _ hy => pot_lip hA hS lo hi hx hy)
    (dual_bound hu hb ht) (pot_bounds hA hS lo hi ht).1 hv

end Canc
