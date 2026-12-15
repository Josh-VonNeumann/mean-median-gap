import Gram
import Mathlib.Tactic.Linarith

/-!
# One-sided comparison for increment densities

The dominating measure may have atoms and need not be finite. The
density difference d has the orientation candidate minus competitor.
Only the two tested products have to be integrable. This module proves
the comparison at a specified cut, independently of the construction
of the optimizing path.
-/

noncomputable section
open Set MeasureTheory
namespace AtomicTail

def K (t s : ℝ) := min s t - s*t

/-- A midpoint convention at the split, including a possible atom. -/
def weight (m s : ℝ) : ℝ := if s < m then -s else if m < s then 1-s else 0

def rightTest (t z : ℝ) : ℝ := if z < 1 then K t z / (1-z) else t

def leftTest (t z : ℝ) : ℝ := rightTest (1-t) (1-z)

/-- A partially used atom at z is unconstrained when m < z. -/
def First (m z s d : ℝ) : Prop :=
  (s ≤ m → d ≤ 0) ∧ (m < s → s < z → 0 ≤ d) ∧ (z < s → d ≤ 0)

/-- A partially used atom at z is unconstrained when z < m. -/
def Third (m z s d : ℝ) : Prop :=
  (m ≤ s → 0 ≤ d) ∧ (s < m → z < s → d ≤ 0) ∧ (s < z → 0 ≤ d)

def Middle (m s d : ℝ) : Prop :=
  (s < m → d ≤ 0) ∧ (m < s → 0 ≤ d)

variable {m t s z d : ℝ}

private theorem refl_mem (ht : t ∈ Ioo (0:ℝ) 1) : 1-t ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

private theorem K_pos (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < K t s :=
  sub_pos.mpr (lt_min (mul_lt_of_lt_one_right hs.1 ht.2)
    (mul_lt_of_lt_one_left ht.1 hs.2))

private theorem K_refl (t s : ℝ) : K (1-t) (1-s) = K t s := by
  unfold K
  rcases le_total s t with h|h
  · rw [min_eq_left h,min_eq_right (sub_le_sub_left h 1)]
    ring
  · rw [min_eq_right h,min_eq_left (sub_le_sub_left h 1)]
    ring

private theorem weight_refl (m s : ℝ) : weight (1-m) (1-s) = -weight m s := by
  unfold weight
  rcases lt_trichotomy s m with h|h|h
  · rw [if_neg (by linarith : ¬ 1-s < 1-m),if_pos (by linarith : 1-m < 1-s),if_pos h]
    ring
  · simp [h]
  · rw [if_pos (by linarith : 1-s < 1-m),if_neg (not_lt.mpr h.le),if_pos h]

private theorem right_bounds (ht : t ∈ Ioo (0:ℝ) 1) (hz : 0 < z) :
    0 < rightTest t z ∧ rightTest t z ≤ t := by
  unfold rightTest
  split_ifs with h
  · refine ⟨div_pos (K_pos ht ⟨hz,h⟩) (sub_pos.mpr h),?_⟩
    apply (div_le_iff₀ (sub_pos.mpr h)).mpr
    unfold K
    linarith only [min_le_right z t]
  · exact ⟨ht.1,le_rfl⟩

private theorem right_mono (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (hsz : s ≤ z) : rightTest t s ≤ rightTest t z := by
  by_cases hz : z < 1
  · rw [rightTest,rightTest,if_pos hs.2,if_pos hz,K,K,
      div_le_div_iff₀ (sub_pos.mpr hs.2) (sub_pos.mpr hz)]
    rcases le_total t s with h|h
    · rw [min_eq_right h,min_eq_right (h.trans hsz)]
      exact le_of_eq (by ring)
    rw [min_eq_left h]
    rcases le_total t z with h'|h'
    · rw [min_eq_right h']
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hz.le)]
    · rw [min_eq_left h']
      linarith only [mul_nonneg (sub_nonneg.mpr hsz) (sub_nonneg.mpr ht.2.le)]
  · rw [show rightTest t z = t by rw [rightTest,if_neg hz]]
    exact (right_bounds ht hs.1).2

private theorem first_point (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : 0 < z) (hd : First m z s d) :
    K t s * d ≤ rightTest t z * (weight m s*d) := by
  rw [← mul_assoc]
  rcases le_or_gt s m with h|h
  · have hw : weight m s ≤ 0 := by
      unfold weight
      rw [if_neg (not_lt.mpr h)]
      split_ifs
      · exact neg_nonpos.mpr hs.1.le
      · exact le_rfl
    exact mul_le_mul_of_nonpos_right
      ((mul_nonpos_of_nonneg_of_nonpos (right_bounds ht hz).1.le hw).trans
        (K_pos ht hs).le) (hd.1 h)
  rw [weight, if_neg (not_lt.mpr h.le), if_pos h]
  have hK : rightTest t s * (1-s) = K t s := by
    rw [rightTest, if_pos hs.2, div_mul_cancel₀ _ (sub_pos.mpr hs.2).ne']
  rcases lt_trichotomy s z with h'|h'|h'
  · apply mul_le_mul_of_nonneg_right _ (hd.2.1 h h')
    exact hK.ge.trans (mul_le_mul_of_nonneg_right (right_mono ht hs h'.le)
      (sub_nonneg.mpr hs.2.le))
  · rw [← h',hK]
  · apply mul_le_mul_of_nonpos_right _ (hd.2.2 h')
    exact (mul_le_mul_of_nonneg_right (right_mono ht ⟨hz,h'.trans hs.2⟩ h'.le)
      (sub_nonneg.mpr hs.2.le)).trans hK.le

private theorem third_point (ht : t ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : z < 1) (hd : Third m z s d) :
    -(K t s * d) ≤ leftTest t z * (weight m s*d) := by
  have h : First (1-m) (1-z) (1-s) (-d) :=
    ⟨fun h => neg_nonpos.mpr (hd.1 (by linarith)),
     fun h h' => neg_nonneg.mpr (hd.2.1 (by linarith) (by linarith)),
     fun h => neg_nonpos.mpr (hd.2.2 (by linarith))⟩
  have hh := first_point (refl_mem ht) (refl_mem hs) (sub_pos.mpr hz) h
  rw [K_refl, weight_refl, neg_mul_neg, mul_neg] at hh
  exact hh

abbrev ranks (β : Measure ℝ) := β.restrict (Ioo (0:ℝ) 1)

def tailDiff (β : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ s, K t s * f s ∂ranks β

def gapDiff (β : Measure ℝ) (f : ℝ → ℝ) (m : ℝ) :=
  ∫ s, weight m s * f s ∂ranks β

variable {β : Measure ℝ} {f : ℝ → ℝ}

/-- Stage one, allowing an empty right cut and a cut at rank one. -/
theorem first_cut (ht : t ∈ Ioo (0:ℝ) 1) (hm : 0 < m) (hz : m ≤ z)
    (hk : Integrable (fun s => K t s * f s) (ranks β))
    (hg : Integrable (fun s => weight m s * f s) (ranks β))
    (hf : ∀ᵐ s ∂ranks β, First m z s (f s)) :
    0 < rightTest t z ∧ rightTest t z ≤ t ∧
    tailDiff β f t ≤ rightTest t z * gapDiff β f m := by
  have hp := hm.trans_le hz
  obtain ⟨hl,hu⟩ := right_bounds ht hp
  refine ⟨hl,hu,?_⟩
  rw [tailDiff,gapDiff,← integral_const_mul]
  refine integral_mono_ae hk (hg.const_mul _) ?_
  have hd : ∀ᵐ s ∂ranks β, s ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hd,hf] with s hs h
  exact first_point ht hs hp h

/-- Stage three, including the cut at rank zero. -/
theorem third_cut (ht : t ∈ Ioo (0:ℝ) 1) (hm : m < 1) (hz : z ≤ m)
    (hk : Integrable (fun s => K t s * f s) (ranks β))
    (hg : Integrable (fun s => weight m s * f s) (ranks β))
    (hf : ∀ᵐ s ∂ranks β, Third m z s (f s)) :
    0 < leftTest t z ∧ leftTest t z ≤ 1-t ∧
    -tailDiff β f t ≤ leftTest t z * gapDiff β f m := by
  have hp := hz.trans_lt hm
  obtain ⟨hl,hu⟩ := right_bounds (refl_mem ht) (sub_pos.mpr hp)
  refine ⟨hl,hu,?_⟩
  rw [tailDiff,gapDiff,← integral_const_mul,← integral_neg]
  refine integral_mono_ae hk.neg (hg.const_mul _) ?_
  have hd : ∀ᵐ s ∂ranks β, s ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hd,hf] with s hs h
  exact third_point ht hs hp h

/-- Stage two. At the atom the weight is zero and either choice is
available when the density difference vanishes there. -/
theorem median_atom_ae (ht : t ∈ Ioo (0:ℝ) 1) (hm : m ∈ Ioo (0:ℝ) 1)
    (hk : Integrable (fun s => K t s * f s) (ranks β))
    (hg : Integrable (fun s => weight m s * f s) (ranks β))
    (hf : ∀ᵐ s ∂ranks β, Middle m s (f s)) :
    ((∀ᵐ s ∂ranks β, s = m → f s ≤ 0) → tailDiff β f t ≤ t * gapDiff β f m) ∧
    ((∀ᵐ s ∂ranks β, s = m → 0 ≤ f s) → -tailDiff β f t ≤ (1-t) * gapDiff β f m) := by
  have hd : ∀ᵐ s ∂ranks β, s ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  constructor
  · intro ha
    have h : ∀ᵐ s ∂ranks β, First m 1 s (f s) := by
      filter_upwards [hd,hf,ha] with s hs h hsplit
      refine ⟨?_,fun h' _ => h.2 h',fun h' => (not_lt_of_ge hs.2.le h').elim⟩
      intro h'
      rcases h'.eq_or_lt with h'|h'
      · exact hsplit h'
      · exact h.1 h'
    simpa [rightTest] using (first_cut ht hm.1 hm.2.le hk hg h).2.2
  · intro ha
    have h : ∀ᵐ s ∂ranks β, Third m 0 s (f s) := by
      filter_upwards [hd,hf,ha] with s hs h hsplit
      refine ⟨?_,fun h' _ => h.1 h',fun h' => (not_lt_of_ge hs.1.le h').elim⟩
      intro h'
      rcases h'.eq_or_lt with h'|h'
      · exact hsplit h'.symm
      · exact h.2 h'
    simpa [leftTest,rightTest] using (third_cut ht hm.2 hm.1.le hk hg h).2.2

/-- Stage two. At the atom the weight is zero and either choice is
available when the density difference vanishes there. -/
theorem median_atom (ht : t ∈ Ioo (0:ℝ) 1) (hm : m ∈ Ioo (0:ℝ) 1)
    (hk : Integrable (fun s => K t s * f s) (ranks β))
    (hg : Integrable (fun s => weight m s * f s) (ranks β))
    (hf : ∀ᵐ s ∂ranks β, Middle m s (f s)) :
    (f m ≤ 0 → tailDiff β f t ≤ t * gapDiff β f m) ∧
    (0 ≤ f m → -tailDiff β f t ≤ (1-t) * gapDiff β f m) := by
  have h := median_atom_ae ht hm hk hg hf
  exact ⟨fun h₀ => h.1 (Filter.Eventually.of_forall fun s hs => by rwa [hs]),
    fun h₀ => h.2 (Filter.Eventually.of_forall fun s hs => by rwa [hs])⟩

/-- At a null split, both tests apply for any choice of the density
representative at the split. -/
theorem no_atom (ht : t ∈ Ioo (0:ℝ) 1) (hm : m ∈ Ioo (0:ℝ) 1)
    (hk : Integrable (fun s => K t s * f s) (ranks β))
    (hg : Integrable (fun s => weight m s * f s) (ranks β))
    (hf : ∀ᵐ s ∂ranks β, Middle m s (f s)) (hn : ranks β {m} = 0) :
    tailDiff β f t ≤ t * gapDiff β f m ∧
    -tailDiff β f t ≤ (1-t) * gapDiff β f m := by
  have h := median_atom_ae ht hm hk hg hf
  have hne : ∀ᵐ s ∂ranks β, s ≠ m := by
    rw [ae_iff]
    simpa only [not_not, ne_eq, setOf_eq_eq_singleton] using hn
  exact ⟨h.1 (hne.mono fun _ hs he => (hs he).elim),
    h.2 (hne.mono fun _ hs he => (hs he).elim)⟩

end AtomicTail
