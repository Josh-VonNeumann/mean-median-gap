import RankCone
import Gram

/-!
# Exact distance under a one-sided tail comparison

The clipped quantile h is specified by the shape of its integrated tail:
it lies above the obstacle, touches it up to a, and is affine from a to 1.
The proof needs no first-order optimality hypothesis, no selection of a
maximizer on a sphere and no assumed sequence of extremizers.
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace RankCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k : ℝ → E} {f h g : E} {δ a v : ℝ}

def admissible (k : ℝ → E) (f : E) (δ : ℝ) : Set E :=
  {g | Inc k g ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ⟪k t,f⟫_ℝ - t * δ ≤ ⟪k t,g⟫_ℝ}

structure Clip (k : ℝ → E) (f h : E) (δ a : ℝ) : Prop where
  left : 0 ≤ a
  right : a ≤ 1
  mem : h ∈ admissible k f δ
  contact : ∀ t : ℝ, 0 ≤ t → t ≤ a → ⟪k t,h⟫_ℝ = ⟪k t,f⟫_ℝ - t * δ
  chord : ∀ t : ℝ, a ≤ t → t ≤ 1 →
    (1 - a) * ⟪k t,h⟫_ℝ = (1 - t) * ⟪k a,h⟫_ℝ

/-- Concavity relative to the right endpoint, proved from the covariance
kernel. It also holds for L² limits of positive step combinations. -/
theorem chord_bound (K : Kernel k) (hg : Inc k g)
    (ha : 0 ≤ a) {t : ℝ} (hat : a ≤ t) (ht : t ≤ 1) :
    (1 - t) * ⟪k a,g⟫_ℝ ≤ (1 - a) * ⟪k t,g⟫_ℝ := by
  have ht0 := ha.trans hat
  have ha1 := hat.trans ht
  have rule : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ⟪k x,(1-t) • k a⟫_ℝ ≤ ⟪k x,(1-a) • k t⟫_ℝ := by
    intro x hx hx1
    rw [real_inner_smul_right, real_inner_smul_right]
    rcases le_total x a with hxa | hax
    · rw [K x a hx hxa ha1, K x t hx (hxa.trans hat) ht]
      exact le_of_eq (by ring)
    rw [real_inner_comm (k a) (k x), K a x ha hax hx1]
    rcases le_total x t with hxt | htx
    · rw [K x t hx hxt ht]
      linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hax)]
    · rw [real_inner_comm (k t) (k x), K t x ht0 htx hx1]
      linarith only [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hat)]
  have hh := test hg rule
  rwa [real_inner_smul_right, real_inner_smul_right, real_inner_comm (k a) g,
    real_inner_comm (k t) g] at hh

theorem least (K : Kernel k) (H : Clip k f h δ a) (hg : g ∈ admissible k f δ)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : ⟪k t,h⟫_ℝ ≤ ⟪k t,g⟫_ℝ := by
  rcases le_or_gt t a with hta | hat
  · rw [H.contact t ht hta]
    exact hg.2 t ht ht'
  have hb : ⟪k a,h⟫_ℝ ≤ ⟪k a,g⟫_ℝ := by
    rw [H.contact a H.left le_rfl]
    exact hg.2 a H.left H.right
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hat.trans_le ht'))
  rw [H.chord t hat.le ht']
  exact (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht')).trans
    (chord_bound K hg.1 H.left hat.le ht')

theorem data (K : Kernel k) (hf : Inc k f) (H : Clip k f h δ a) :
    Prescribed.Data (admissible k f δ) f h (spike k) where
  support_f _ hg := test hf (least K H hg)
  support_h _ hg := test H.mem.1 (least K H hg)
  unit := spike_unit K
  ray n t ht := by
    refine ⟨.sum H.mem.1 (.scale _ ht (spike_inc _ n)), ?_⟩
    intro x hx hx1
    rw [inner_add_right, real_inner_smul_right, spike, real_inner_smul_right]
    exact (H.mem.2 x hx hx1).trans (le_add_of_nonneg_right
      (mul_nonneg ht (mul_nonneg (by unfold factor; positivity)
        (kernel_bounds K hx hx1 (rank_mem n).1 (rank_mem n).2).1)))
  vanish := spike_limit K hf

/-- Exact characterization for the concrete cone in real L²(0,1). -/
theorem exact_comparison {f h : Gram.E} (hf : Inc Gram.k f)
    (H : Clip Gram.k f h δ a) (v : ℝ) :
    ((∃ g ∈ admissible Gram.k f δ, ‖g‖ ^ 2 = v) ↔ ‖h‖ ^ 2 ≤ v) ∧
    (‖h‖ ^ 2 ≤ v → IsLUB (Prescribed.scores (admissible Gram.k f δ) f v)
      (‖f - h‖ ^ 2 + v - ‖h‖ ^ 2)) := by
  have cert := data Gram.inner_k hf H
  refine ⟨cert.feasible_iff, fun hv => ?_⟩
  have he : ⟪f,h⟫_ℝ = ‖f‖ ^ 2 - (‖f‖ ^ 2 - ⟪f,h⟫_ℝ) := by ring
  rw [show ‖f-h‖^2 + v - ‖h‖^2 = v - ‖f‖^2 + 2 * (‖f‖^2 - ⟪f,h⟫_ℝ) by
    rw [norm_sub_sq_real]; ring]
  exact cert.sharp he hv

end RankCone
