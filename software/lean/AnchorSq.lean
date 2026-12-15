import Anchor

/-!
# Anchored second moment under a variance ceiling

The centered second moment and the squared translation are each bounded
by a constant times min(δ,τ-m), uniformly in the switching rank. The
plateau in Band.anchor_lower gives the reverse order.
-/
noncomputable section
open Set MeasureTheory Gram
namespace Canc

variable {m τ A B η δ : ℝ} {g h f a b : ℝ → ℝ}

theorem anchored_second (hf : Integrable f μ) :
    (∫ x, (anchored f x)^2 ∂μ) = energy f + (changeQ f 0)^2 := by
  have eq (x : ℝ) : (anchored f x)^2 =
      (changeQ f x)^2 - (2*changeQ f 0)*changeQ f x + (changeQ f 0)^2 := by
    rw [anchored_center hf]
    ring
  have hi := integrable_changeQ_sq hf
  have hm := (integrable_changeQ hf).const_mul (2*changeQ f 0)
  have hμ : μ.real univ = 1 := by simp [measureReal_def, μ, Real.volume_Ioc]
  simp_rw [eq]
  rw [integral_add (hi.sub' hm) (integrable_const _),integral_sub hi hm,integral_const_mul,
    changeQ_mean_zero hf,mul_zero,sub_zero,integral_const,hμ,one_smul]
  rfl

private theorem at_split (g h : ℝ → ℝ) (m : ℝ) :
    changeQ (fun t => g t - h t) m = deficit m g h := by
  rw [changeQ,deficit,← integral_neg]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  unfold gapWeight
  dsimp only
  split_ifs <;> ring

namespace Band

private theorem cubic_estimate (hm : 0 ≤ m) (hmt : m ≤ τ) (ht : τ ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    (scaleSq m τ δ 0)^3 ≤ 64*(min δ (τ-m))^2 := by
  let L := scaleSq m τ δ 0
  have hn : 0 ≤ L := scale_nonneg hmt hd le_rfl
  have hle : L ≤ min ((Real.sqrt δ+(1-τ))^2) (τ-m) := by
    unfold L scaleSq
    dsimp only
    rw [add_zero]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hz := hle.trans (min_le_right _ _)
  have hu := hle.trans (min_le_left _ _)
  have hq := sub_nonneg.mpr ht
  have hs := Real.sqrt_nonneg δ
  change L^3 ≤ _
  rcases le_total δ (τ-m) with hl | hl
  · rw [min_eq_left hl]
    rcases le_or_gt (1-τ) (Real.sqrt δ) with hh | hh
    · have hL : L ≤ 4*δ := by
        have hx := pow_le_pow_left₀ (add_nonneg hs hq)
          (add_le_add (le_refl (Real.sqrt δ)) hh) 2
        linarith only [hu,hx,Real.sq_sqrt hd]
      linarith only [pow_le_pow_left₀ hn hL 3,mul_le_mul_of_nonneg_left hd' (sq_nonneg δ)]
    · have hp := hs.trans_lt hh
      have hx : L ≤ 4*(1-τ)^2 := by
        have h₀ := pow_le_pow_left₀ (add_nonneg hs hq) (add_le_add hh.le (le_refl (1-τ))) 2
        linarith only [hu,h₀]
      have hy : L*(1-τ) ≤ δ := by
        apply (le_div_iff₀ hp).mp
        unfold L scaleSq
        dsimp only
        simp only [if_pos (sub_pos.mp hp),add_zero]
        exact min_le_right _ _
      linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg L),
        pow_le_pow_left₀ (mul_nonneg hn hq) hy 2,sq_nonneg δ]
  · rw [min_eq_right hl]
    have hz' : τ-m ≤ 1 := by linarith
    linarith only [pow_le_pow_left₀ hn hz 3,mul_le_mul_of_nonneg_left hz' (sq_nonneg (τ-m)),
      sq_nonneg (τ-m)]

/-- Uniform bound for the square of the anchored L² error. -/
theorem anchor_sq_upper (H : Bounds a b A B) (hg : Fits a b g)
    (hη : 0 < η) (hm : η ≤ m) (hmt : m ≤ τ) (ht : τ ≤ 1)
    (hd : 0 ≤ δ) (hdm : δ ≤ 1-m)
    (hceil : τ < 1 → energy g ≤ energy (arc a b m τ))
    (hgap : score m (arc a b m τ) - score m g ≤ δ) :
    let C := 20*(B/A)^2/η * (1+B/A)
    let f := fun t => g t - arc a b m τ t
    (∫ x, (anchored f x)^2 ∂μ) ≤ (32*(1+C)^2 + 4+16*C)*min δ (τ-m) := by
  intro C f
  have ha := H.pos
  have hb := H.pos.trans_le H.le
  have hC : 0 ≤ C := by unfold C; positivity
  have hpm := hη.trans_le hm
  have hδ : δ ≤ 1 := by linarith
  have hh := H.left_fits.arc_fits H.right_fits m τ
  have hf : Integrable f μ := hg.1.sub hh.1
  have hl := anchor_upper H hg hη hm hmt ht hd hdm hceil hgap
  have hpos : 0 ≤ anchored f m := hl.1
  have hab : (anchored f m)^2 ≤ (4+16*C)*min δ (τ-m) := hl.2
  rw [← deficit_score hg.1 hh.1] at hgap
  have hu := ceiling_rates hg.1 hh.1 H.pos H.le (H.sum_lo hg hh) (H.sum_hi hg hh)
    hpm hmt ht (lower_sign hg m τ) (H.unit_diff hg hh) hceil hgap hd hdm hη hm
  have hmass : (∫ t, |f t| ∂μ)^2 ≤ 16*C*scaleSq m τ δ 0 := hu.1
  have hz : scaleSq m τ δ 0 ≤ τ-m := by
    unfold scaleSq
    dsimp only
    rw [add_zero]
    split_ifs
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have off : (changeQ f 0)^2 ≤ (4+16*C)*min δ (τ-m) := by
    rcases le_total (τ-m) δ with h | h
    · rw [min_eq_right h]
      have h0 := changeQ_bound hf 0
      rw [Real.norm_eq_abs] at h0
      calc
        _ = |changeQ f 0|^2 := (sq_abs _).symm
        _ ≤ _ := (pow_le_pow_left₀ (abs_nonneg _) h0 2).trans (hmass.trans
          ((mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 16*C)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sub_nonneg.mpr hmt))))
    · have h0 : 0 ≤ deficit m g (arc a b m τ) := by
        rw [deficit_score hg.1 hh.1]
        have he := lower_ceiling H hpm hmt ht
          (V := max (energy g) (energy (arc a b m τ))) (le_max_right _ _)
          (fun h' => max_le (hceil h') le_rfl)
        exact sub_nonneg.mpr (he.2.2 g hg (le_max_left _ _)).1
      have hs : changeQ f m = deficit m g (arc a b m τ) := at_split _ _ _
      have hx := anchored_center hf m
      rw [hs] at hx
      rcases le_total (changeQ f 0) 0 with hneg | hnon
      · have hb' : -changeQ f 0 ≤ anchored f m := by linarith only [hx,h0]
        rw [← sq_abs (changeQ f 0),abs_of_nonpos hneg]
        exact (pow_le_pow_left₀ (neg_nonneg.mpr hneg) hb' 2).trans hab
      · have hy : changeQ f 0 ≤ δ := by linarith only [hx,hgap,hpos]
        rw [min_eq_left h]
        linarith only [pow_le_pow_left₀ hnon hy 2,mul_le_mul_of_nonneg_left hδ hd,hd,
          mul_nonneg hC hd]
  have h2 := hu.2.2
  simp_rw [← changeQ_sub hg.1 hh.1] at h2
  have h4 : (energy f)^2 ≤ 16*C^3*(scaleSq m τ δ 0)^3 := h2
  have h3 : C^3 ≤ (1+C)^4 := by
    exact (pow_le_pow_left₀ hC (le_add_of_nonneg_left zero_le_one) 3).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right hC) (by norm_num))
  have hd0 : 0 ≤ min δ (τ-m) := le_min hd (sub_nonneg.mpr hmt)
  have hE : energy f ≤ 32*(1+C)^2 * min δ (τ-m) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hz' := cubic_estimate hpm.le hmt ht hd hδ
    linarith only [h4,mul_le_mul_of_nonneg_left hz' (pow_nonneg hC 3),
      mul_le_mul_of_nonneg_right h3 (sq_nonneg (min δ (τ-m)))]
  rw [anchored_second hf]
  linarith only [off,hE]

end Band
end Canc
