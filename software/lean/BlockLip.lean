import BlockModel

/-!
# Dependence of the two trial families on interval length

The L¹ distance between two trial sums is controlled even when their
common, fixed block overlaps the moving endpoint. It cancels exactly.
-/

noncomputable section
open Set MeasureTheory Gram
namespace Canc

private theorem area {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (c : ℝ) :
    (∫ x, block a b c x ∂μ) = (b-a)*c := by
  have hs : Ioc a b ⊆ Ioc (0 : ℝ) 1 := fun _ hx => ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  rw [block, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hs,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem moving_right {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1) (hy' : y ≤ 1) (hr : 0 ≤ r) :
    (∫ t, |block 0 x r t - block 0 y r t| ∂μ) = |x-y| * r := by
  wlog h : x ≤ y generalizing x y
  · simp_rw [abs_sub_comm (block 0 x r _) (block 0 y r _), abs_sub_comm x y]
    exact this hy hx hy' hx' (le_of_not_ge h)
  rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h), ← area hx h hy']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [block, indicator, mem_Ioc]
  rcases le_or_gt t 0 with h0 | h0
  · simp [not_lt.mpr h0, not_lt.mpr (h0.trans hx)]
  rcases le_or_gt t x with ht | ht
  · simp [h0,ht,ht.trans h,not_lt.mpr ht]
  rcases le_or_gt t y with hy | hy
  · simp [h0,ht,hy,not_le.mpr ht,abs_of_nonneg hr]
  simp [not_le.mpr ht,not_le.mpr hy]

private theorem moving_left {x y b r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ b) (hy' : y ≤ b) (hb : b ≤ 1) (hr : 0 ≤ r) :
    (∫ t, |block x b (-r) t - block y b (-r) t| ∂μ) = |x-y| * r := by
  wlog h : x ≤ y generalizing x y
  · simp_rw [abs_sub_comm (block x b (-r) _) (block y b (-r) _), abs_sub_comm x y]
    exact this hy hx hy' hx' (le_of_not_ge h)
  rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h), ← area hx h (hy'.trans hb)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [block, indicator, mem_Ioc]
  rcases le_or_gt t x with ht | ht
  · simp [not_lt.mpr ht, not_lt.mpr (ht.trans h)]
  rcases le_or_gt t y with hy | hy
  · simp [ht,hy,hy.trans hy',not_lt.mpr hy,abs_of_nonneg hr]
  simp [ht,hy,not_le.mpr hy]

variable {m τ ρ A B : ℝ} {T : (ℝ → ℝ) → ℝ → ℝ}

theorem endpoint_lip {s q l : ℝ} (H : BlockModel m τ ρ A B T)
    (hs : 0 < s) (hs' : s ≤ 1) (hr : 0 ≤ ρ)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
    (∫ t, |T (blocks 0 (x*s) (1-q-l) (1-q) ρ (-ρ)) t -
      T (blocks 0 (y*s) (1-q-l) (1-q) ρ (-ρ)) t| ∂μ) ≤ ρ*s*|x-y| := by
  rw [integral_congr_ae (H.iso _ _)]
  simp only [blocks, add_sub_add_right_eq_sub]
  rw [moving_right (mul_nonneg hx.1 hs.le) (mul_nonneg hy.1 hs.le)
    ((mul_le_of_le_one_left hs.le hx.2).trans hs') ((mul_le_of_le_one_left hs.le hy.2).trans hs')
    hr, ← sub_mul, abs_mul, abs_of_pos hs]
  exact le_of_eq (by ring)

theorem switch_lip {q l N : ℝ} (H : BlockModel m τ ρ A B T)
    (hl : 0 < l) (hq : 0 ≤ q) (hfit : 0 ≤ 1-q-N*l) (hr : 0 ≤ ρ)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) N) (y : ℝ) (hy : y ∈ Icc (0:ℝ) N) :
    (∫ t, |T (blocks (1-q) (1-q+l) (1-q-x*l) (1-q) ρ (-ρ)) t -
      T (blocks (1-q) (1-q+l) (1-q-y*l) (1-q) ρ (-ρ)) t| ∂μ) ≤ ρ*l*|x-y| := by
  rw [integral_congr_ae (H.iso _ _)]
  simp only [blocks, add_sub_add_left_eq_sub]
  have fit (z : ℝ) (hz : z ∈ Icc (0:ℝ) N) : 0 ≤ 1-q-z*l := by
    linarith only [hfit,mul_le_mul_of_nonneg_right hz.2 hl.le]
  rw [moving_left (fit x hx) (fit y hy) (sub_le_self _ (mul_nonneg hx.1 hl.le))
    (sub_le_self _ (mul_nonneg hy.1 hl.le)) (sub_le_self _ hq) hr,
    show 1-q-x*l-(1-q-y*l) = (y-x)*l by ring, abs_mul, abs_of_pos hl, abs_sub_comm y x]
  exact le_of_eq (by ring)
end Canc
