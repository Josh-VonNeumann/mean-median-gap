import LowerScale
import Roots

/-!
# Oriented perturbations for lower estimates

A signed change is positive outside the middle interval and negative
inside. The sum of the two slopes can depend on the perturbation.
-/

noncomputable section
open Set MeasureTheory Gram
namespace Canc

def AdmissibleBlock (m τ ρ : ℝ) (f : ℝ → ℝ) : Prop :=
  Integrable f μ ∧ (∀ᵐ t ∂μ, |f t| ≤ ρ ∧ (t ≤ m ∨ τ < t → 0 ≤ f t) ∧
    (m < t → t ≤ τ → f t ≤ 0))

structure BlockModel (m τ ρ A B : ℝ) (T : (ℝ → ℝ) → ℝ → ℝ) : Prop where
  band : ∀ f, AdmissibleBlock m τ ρ f → Roots.Band A B (T f)
  iso : ∀ f g, ∀ᵐ t ∂μ, |T f t - T g t| = |f t - g t|

/-- The sign of the deficit is constrained, as in the stronger version
of the lower estimate. The variance condition is absolute. -/
def BlockSet (m τ ρ A δ e : ℝ) (T : (ℝ → ℝ) → ℝ → ℝ) : Set (ℝ → ℝ) :=
  {f | AdmissibleBlock m τ ρ f ∧
    -(∫ t, gapWeight m t * f t ∂μ) ∈ Icc 0 δ ∧
    |∫ t, pot (T f) t * f t ∂μ| ≤ A*e}

def block (a b c : ℝ) : ℝ → ℝ := (Ioc a b).indicator (fun _ => c)

def blocks (a b c d ρ σ : ℝ) : ℝ → ℝ := fun t => block a b ρ t + block c d σ t

end Canc
