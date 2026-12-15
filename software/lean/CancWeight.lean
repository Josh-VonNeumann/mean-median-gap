import CancProject

/-!
# The signed weight controls the distance to a zero

The gap weight changes sign at the target rank m. To its right, the
potential divided by the remaining tail length crosses D at the
switching rank τ. The resulting product controls the distance to the
nearest of 0, τ and 1.
-/
noncomputable section
open Set

namespace Canc

def gapWeight (m t : ℝ) := if t < m then -t else 1-t

private theorem near_product {τ t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (1-τ)/2 * near τ t ≤ (1-t)*|t-τ| := by
  have hx := sub_nonneg.mpr ht.2.le
  have hy := abs_nonneg (t-τ)
  have hne : 0 ≤ near τ t := le_min ht.1 (le_min hy hx)
  have hl : near τ t ≤ |t-τ| := (min_le_right _ _).trans (min_le_left _ _)
  have hr : near τ t ≤ 1-t := (min_le_right _ _).trans (min_le_right _ _)
  have h : 1-τ ≤ 1-t + |t-τ| := by linarith only [le_abs_self (t-τ)]
  linarith only [mul_le_mul_of_nonneg_right h hne, mul_le_mul_of_nonneg_left hl hx,
    mul_le_mul_of_nonneg_left hr hy]

/-- The pointwise bound underlying the weighted estimate. At the left
of m only positivity of the potential is needed. -/
theorem weight_point {A B m τ t D V y : ℝ} (ha : 0 < A) (hab : A ≤ B)
    (hm : 0 < m) (hmτ : m ≤ τ) (hτ : τ < 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hd : 0 < D) (hdb : D ≤ B) (hv : 0 ≤ V)
    (hleft : m ≤ t → t ≤ τ → A*(τ-t) ≤ D - V/(1-t))
    (hright : τ ≤ t → A*(t-τ) ≤ V/(1-t) - D)
    (pos : t < m ∨ τ < t → 0 ≤ y) (neg : m ≤ t → t ≤ τ → y ≤ 0) :
    (A/B * (1-τ) / 2) * (near τ t * |y|) ≤ V * y / D - gapWeight m t * y := by
  have hb : 0 < B := ha.trans_le hab
  have hq : 0 < 1 - τ := sub_pos.mpr hτ
  have hx : 0 < 1 - t := sub_pos.mpr ht.2
  rw [← mul_assoc]
  unfold gapWeight
  split
  · rename_i hl
    have hy := pos (Or.inl hl)
    have h1 : A/B * (1-τ) ≤ 1 :=
      (mul_le_of_le_one_right (div_nonneg ha.le hb.le)
        (sub_le_self 1 (hm.le.trans hmτ))).trans ((div_le_one hb).mpr hab)
    have h2 : A/B * (1-τ) / 2 * near τ t ≤ t :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity : 0 ≤ A/B * (1-τ) / 2)).trans
        (mul_le_of_le_one_left ht.1 (by linarith only [h1]))
    rw [abs_of_nonneg hy, neg_mul, sub_neg_eq_add]
    exact (mul_le_mul_of_nonneg_right h2 hy).trans
      (le_add_of_nonneg_left (div_nonneg (mul_nonneg hv hy) hd.le))
  rename_i hl
  have hmt := not_lt.mp hl
  have hnear : A/B * (1-τ) / 2 * near τ t ≤ (1-t)/D * (A * |t-τ|) := by
    calc
      _ = A/B * ((1-τ)/2 * near τ t) := by ring
      _ ≤ A/B * ((1-t) * |t-τ|) :=
        mul_le_mul_of_nonneg_left (near_product ht) (div_nonneg ha.le hb.le)
      _ ≤ A/D * ((1-t) * |t-τ|) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ha.le hd hdb)
          (mul_nonneg hx.le (abs_nonneg _))
      _ = _ := by ring
  have hfac := div_nonneg hx.le hd.le
  rcases le_or_gt t τ with h | h
  · have hy := neg hmt h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hnear
    have hc := hnear.trans (mul_le_mul_of_nonneg_left (hleft hmt h) hfac)
    rw [abs_of_nonpos hy]
    refine (mul_le_mul_of_nonneg_right hc (neg_nonneg.mpr hy)).trans_eq ?_
    field_simp
    ring
  · have hy := pos (Or.inr h)
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at hnear
    have hc := hnear.trans (mul_le_mul_of_nonneg_left (hright h.le) hfac)
    rw [abs_of_nonneg hy]
    refine (mul_le_mul_of_nonneg_right hc hy).trans_eq ?_
    field_simp
    ring

end Canc
