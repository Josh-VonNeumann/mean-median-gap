import EnvelopePower
import PairMoment
import TwoAtom

/-!
# No smaller constant works

The explicit examples here are members of the very same rank comparison
class used in the upper bound. The tolerance can be arbitrarily small.
-/

noncomputable section
open Filter MeasureTheory Gram Topology
open scoped InnerProductSpace
namespace Sharp

def Common (f g H : E) (δ : ℝ) : Prop :=
  Increasing f ∧ Centered f ∧ g ∈ comparison f δ ∧ ‖g‖ ^ 2 = ‖f‖ ^ 2 ∧
  Increasing H ∧ Centered H ∧ Increasing (H-f) ∧ Increasing (H-g)

theorem pair_common {e : ℝ} (he : 0 < e) (hu : e < 1/2) :
    Common (Pair.f e) (Pair.g e) (Pair.H e) e :=
  ⟨Pair.f_inc e, Pair.f_centered he.le hu.le, Pair.g_mem he.le hu.le,
    Pair.same_variance he.le hu.le, Pair.H_inc e, Pair.H_centered he.le hu.le,
    Pair.H_sub_f_inc e, Pair.H_sub_g_inc e⟩

private theorem pair_value {e : ℝ} (he : 0 < e) (hu : e < 1/2) :
    ‖Pair.f e - Pair.g e‖ ^ 2 = 2 * TwoAtom.gap e := by
  change _ = 2 * (e*(1-e) - e*Real.sqrt (e*(1-e)))
  linarith only [Pair.score he.le hu.le]

private theorem pair_moment {e : ℝ} (he : 0 < e) (hu : e < 1/2) (p : ℝ) :
    moment (Pair.H e) p = TwoAtom.moment p e := Pair.moment_H he hu p

theorem best_finite {p C : ℝ} (hp : 2 < p) (hC : C < 2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∃ f g H : E, Common f g H δ ∧ FiniteMoment H p ∧
      C * δ ^ ((p-2)/(p-1)) * (moment H p) ^ (1/(p-1)) < ‖f-g‖ ^ 2 := by
  filter_upwards [TwoAtom.finite_sharp hp hC] with e he
  obtain ⟨hl,hr,h⟩ := he
  refine ⟨hl,Pair.f e,Pair.g e,Pair.H e,pair_common hl hr,Pair.finite_H hl hr p,?_⟩
  rwa [pair_value hl hr, pair_moment hl hr, mul_assoc]

theorem best_two {C : ℝ} (hC : C < 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∃ f g H : E, Common f g H δ ∧
      C * ‖H‖ ^ 2 < ‖f-g‖ ^ 2 := by
  filter_upwards [TwoAtom.two_sharp hC] with e he
  obtain ⟨hl,hr,h⟩ := he
  refine ⟨hl,Pair.f e,Pair.g e,Pair.H e,pair_common hl hr,?_⟩
  have hem : ‖Pair.H e‖ ^ 2 = moment (Pair.H e) 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_as_integral, moment]
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.rpow_two, sq_abs, sq]
  rwa [pair_value hl hr, hem, pair_moment hl hr]

theorem best_infty {C : ℝ} (hC : C < 2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∃ (f g H : E) (B : ℝ), Common f g H δ ∧
      (∀ᵐ x ∂μ, |H x| ≤ B) ∧ C * B * δ < ‖f-g‖ ^ 2 := by
  filter_upwards [TwoAtom.infty_sharp hC] with e he
  obtain ⟨hl,hr,h⟩ := he
  refine ⟨hl,Pair.f e,Pair.g e,Pair.H e,TwoAtom.supNorm e,pair_common hl hr,
    Pair.bound_max_H hl hr,?_⟩
  rwa [pair_value hl hr, mul_assoc, mul_comm (TwoAtom.supNorm e) e]

end Sharp
