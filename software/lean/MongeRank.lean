import Transport

/-!
# Dual potentials for a Monge cost on ranks

The maximal forward potential starts at zero. Its forward increment
inequality follows from the supremum construction. To obtain the reverse
inequality, keep the potential up to the first rank, append the cost
increments priced at the second rank and extend to one. This argument
uses only order and the Monge inequality.
-/

noncomputable section
open Set
namespace RankOT

/-- Cost increments in the first variable decrease with the second. -/
def Monge (c : ℝ → ℝ → ℝ) : Prop :=
  ∀ x x' y y', x ≤ x' → y ≤ y' → c x' y' - c x y' ≤ c x' y - c x y

private def Forward (D : ℝ → ℝ → ℝ) (b : ℝ) (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∀ u v, 0 ≤ u → u ≤ v → v ≤ b → f v - f u ≤ D v u - D u u

private def appendAt (D : ℝ → ℝ → ℝ) (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ a then f t else f a + D t b - D a b

variable {D : ℝ → ℝ → ℝ} {a b : ℝ} {f : ℝ → ℝ}

private theorem append_forward (hc : Monge D) (hf : Forward D a f) (ha : 0 ≤ a) (b : ℝ) :
    Forward D b (appendAt D a b f) := by
  refine ⟨by rw [appendAt, if_pos ha, hf.1], ?_⟩
  intro u v hu huv hv
  rw [appendAt, appendAt]
  rcases le_or_gt v a with hva|hva
  · rw [if_pos hva, if_pos (huv.trans hva)]
    exact hf.2 u v hu huv hva
  rw [if_neg (not_le.mpr hva)]
  rcases le_or_gt u a with hua|hua
  · rw [if_pos hua]
    linarith only [hf.2 u a hu hua le_rfl, hc a v u b hva.le (huv.trans hv)]
  rw [if_neg (not_le.mpr hua)]
  linarith only [hc u v u b huv (huv.trans hv)]

private theorem append_value (D : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (hab : a ≤ b) :
    appendAt D a b f b = f a + D b b - D a b := by
  rw [appendAt]
  split
  · rename_i hba
    rw [le_antisymm hba hab]
    ring
  rfl

private def values (D : ℝ → ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {z | ∃ f, Forward D 1 f ∧ f t = z}

private def topForward (D : ℝ → ℝ → ℝ) (t : ℝ) := sSup (values D t)

private theorem base_forward (hc : Monge D) :
    Forward D 1 (fun t => D t 1 - D 0 1) := by
  refine ⟨sub_self _, ?_⟩
  intro u v _ huv hv
  dsimp only
  linarith only [hc u v u 1 huv (huv.trans hv)]

private theorem top_le (hc : Monge D) {t k : ℝ}
    (h : ∀ f, Forward D 1 f → f t ≤ k) : topForward D t ≤ k := by
  refine csSup_le (s := values D t) ⟨_, _, base_forward hc, rfl⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  exact h f hf

private theorem le_top {t : ℝ} (ht : t ∈ unit) (hf : Forward D 1 f) :
    f t ≤ topForward D t := by
  refine le_csSup (s := values D t) ⟨D t 0 - D 0 0, ?_⟩ ⟨f,hf,rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  have h := hg.2 0 t le_rfl ht.1 ht.2
  rwa [hg.1, sub_zero] at h

private theorem top_forward (hc : Monge D) : Forward D 1 (topForward D) := by
  constructor
  · refine le_antisymm (top_le hc fun _ hf => hf.1.le) ?_
    have h := le_top (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩) (base_forward hc)
    rwa [show D 0 1 - D 0 1 = 0 from sub_self _] at h
  intro u v hu huv hv
  rw [sub_le_iff_le_add]
  apply top_le hc
  intro f hf
  linarith only [hf.2 u v hu huv hv, le_top (show u ∈ unit from ⟨hu,huv.trans hv⟩) hf]

private theorem reverse_price (hc : Monge D) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    D b b - D a b ≤ topForward D b - topForward D a := by
  have hpre : Forward D a (topForward D) :=
    ⟨(top_forward hc).1, fun u v hu huv hv =>
      (top_forward hc).2 u v hu huv (hv.trans (hab.trans hb))⟩
  have h := append_forward hc (append_forward hc hpre ha b) (ha.trans hab) 1
  have hk := le_top (show b ∈ unit from ⟨ha.trans hab,hb⟩) h
  rw [appendAt, if_pos le_rfl, append_value D _ hab] at hk
  linarith only [hk]

/-- No continuity or strict monotonicity of either rank map is required. -/
theorem monge_rank {Q R : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hq : Monotone Q) (hr : Monotone R) (hc : Monge c) :
    ∃ F G : ℝ → ℝ, (∀ u ∈ unit, ∀ v ∈ unit, F u + G v ≤ c (Q u) (R v)) ∧
      (∀ t ∈ unit, F t + G t = c (Q t) (R t)) := by
  let D := fun u v => c (Q u) (R v)
  have hd : Monge D := fun x x' y y' hx hy => hc _ _ _ _ (hq hx) (hr hy)
  refine ⟨topForward D, fun v => D v v - topForward D v, ?_, ?_⟩
  · intro u hu v hv
    change topForward D u + (D v v - topForward D v) ≤ D u v
    rcases le_total v u with h|h
    · linarith only [(top_forward hd).2 v u hv.1 h hu.2]
    linarith only [reverse_price hd hu.1 h hv.2]
  · intro t _
    change topForward D t + (D t t - topForward D t) = D t t
    ring

end RankOT
