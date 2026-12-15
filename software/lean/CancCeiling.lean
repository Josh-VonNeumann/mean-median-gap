import CancRates

/-!
# Lower branch under a variance ceiling

For normalized slopes the signed variance loss is controlled by the gap
budget and the length of the switching interval. At the unconstrained
peak even the absolute variance change is controlled by the gap.
-/

noncomputable section
open MeasureTheory Set Gram

namespace Canc

private theorem ceiling_ranks : ∀ᵐ t ∂μ, t ∈ Ico (0 : ℝ) 1 := by
  have hr : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hn : ∀ᵐ t ∂μ, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
  filter_upwards [hr, hn] with t ht h
  exact ⟨ht.1.le, ht.2.lt_of_ne h⟩

/-- Before the switch reaches the endpoint, the signed loss in energy
is bounded by the upper slope bound times the smaller of the gap
budget and a quarter of the width of the switching interval. -/
theorem ceiling_loss {g h : ℝ → ℝ} {A B m τ δ : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ < 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |g t - h t| ≤ 1)
    (hd : deficit m g h ≤ δ) (hd0 : 0 ≤ δ) :
    energy h - energy g ≤ B * min δ ((τ-m)/4) := by
  let S := fun t => g t + h t
  let f := fun t => g t - h t
  have hf : Integrable f μ := hg.sub hh
  have hS : Integrable S μ := hg.add hh
  have hB := hA.le.trans hab
  have hs : τ ∈ Ico (0 : ℝ) 1 := ⟨hm.le.trans hmτ, ht⟩
  have bounds := adj_bounds hA hS lo hi hs
  have hmin := (mul_le_mul_of_nonneg_left hmτ hA.le).trans bounds.1
  have hD := (mul_pos hA hm).trans_le hmin
  have hmax := bounds.2.trans (mul_le_of_le_one_right hB ht.le)
  have iV := test_integrable hf hB (pot_zero S)
    (fun _ ht _ hu => pot_lip hA hS lo hi ht hu)
  have ig := gap_integrable hf m
  have hv : (∫ t, pot S t * f t ∂μ) = energy g - energy h := variance_identity hg hh
  rw [mul_min_of_nonneg _ _ hB]
  refine le_min ?_ ?_
  · have htst : (∫ t, gapWeight m t * f t ∂μ) ≤ (∫ t, pot S t * f t ∂μ) / adj S τ := by
      rw [← integral_div]
      refine integral_mono_ae ig (iV.div_const _) ?_
      filter_upwards [ceiling_ranks, hsign] with t hr h
      have hn := (pot_bounds hA hS lo hi (show t ∈ Icc (0:ℝ) 1 from ⟨hr.1, hr.2.le⟩)).1
      have hpot := (mul_nonneg (mul_nonneg hA.le hr.1) (sub_nonneg.mpr hr.2.le)).trans hn
      have z := weight_point hA hab hm hmτ ht hr hD hmax hpot
        (fun _ h' => adj_lower hA hS lo hr hs h') (adj_lower hA hS lo hs hr) h.1 h.2
      have hnz : 0 ≤ near τ t := le_min hr.1 (le_min (abs_nonneg _) (sub_nonneg.mpr hr.2.le))
      have hq := sub_pos.mpr ht
      have hb := hA.trans_le hab
      exact sub_nonneg.mp (le_trans (by positivity) z)
    rw [hv, le_div_iff₀ hD] at htst
    have hd' : -(∫ t, gapWeight m t * f t ∂μ) ≤ δ := hd
    linarith only [htst, mul_le_mul_of_nonneg_right hd' hD.le,
      mul_le_mul_of_nonneg_left hmax hd0]
  · have ii : Integrable ((Icc m τ).indicator (fun _ => B/4)) μ :=
      (integrable_const _).indicator measurableSet_Icc
    have hlen : (∫ t, (Icc m τ).indicator (fun _ => B/4) t ∂μ) = (τ-m)*(B/4) := by
      have sub : Icc m τ ⊆ Ioc (0 : ℝ) 1 :=
        fun _ h => ⟨hm.trans_le h.1, h.2.trans ht.le⟩
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, measureReal_def,
        Measure.restrict_apply measurableSet_Icc, inter_eq_self_of_subset_left sub,
        Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hmτ)]
    have hz : (∫ t, -(pot S t * f t) ∂μ) ≤ ∫ t, (Icc m τ).indicator (fun _ => B/4) t ∂μ := by
      refine integral_mono_ae iV.neg ii ?_
      filter_upwards [ceiling_ranks, hsign, hlimit] with t hr h hx
      have hp := pot_bounds hA hS lo hi (show t ∈ Icc (0:ℝ) 1 from ⟨hr.1, hr.2.le⟩)
      have h0 := (mul_nonneg (mul_nonneg hA.le hr.1) (sub_nonneg.mpr hr.2.le)).trans hp.1
      change -(pot S t * f t) ≤ _
      by_cases hin : t ∈ Icc m τ
      · rw [indicator_of_mem hin]
        have hw : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
        have hy : -f t ≤ 1 := (neg_le_abs _).trans hx
        rw [← mul_neg]
        refine (mul_le_of_le_one_right h0 hy).trans (hp.2.trans ?_)
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hw hB).trans_eq (by ring)
      · have hout : t < m ∨ τ < t := by
          rcases lt_or_ge t m with hl | hl
          · exact Or.inl hl
          exact Or.inr (lt_of_not_ge (fun hu => hin ⟨hl,hu⟩))
        rw [indicator, if_neg hin]
        exact neg_nonpos.mpr (mul_nonneg h0 (h.1 hout))
    rw [integral_neg, hv, hlen] at hz
    linarith only [hz]

/-- At the free peak the gap controls both signs of the energy error.
The competitor need not lie below the peak in variance. -/
theorem peak_loss {g h : ℝ → ℝ} {A B m δ : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ 1 < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ 1 → g t - h t ≤ 0))
    (hd : deficit m g h ≤ δ) :
    |energy g - energy h| ≤ B * δ := by
  let S := fun t => g t + h t
  let f := fun t => g t - h t
  have hf : Integrable f μ := hg.sub hh
  have hS : Integrable S μ := hg.add hh
  have hB := hA.le.trans hab
  have iV := test_integrable hf hB (pot_zero S)
    (fun _ ht _ hu => pot_lip hA hS lo hi ht hu)
  have ig := gap_integrable hf m
  have hv : (∫ t, pot S t * f t ∂μ) = energy g - energy h := variance_identity hg hh
  rw [← hv, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd hB))
  change _ ≤ B * -(∫ t, gapWeight m t * f t ∂μ)
  rw [← integral_neg, ← integral_const_mul]
  refine integral_mono_ae iV.norm (ig.neg.const_mul _) ?_
  filter_upwards [ceiling_ranks, hsign] with t hr h
  have hp := pot_bounds hA hS lo hi (show t ∈ Icc (0:ℝ) 1 from ⟨hr.1, hr.2.le⟩)
  have h0 := (mul_nonneg (mul_nonneg hA.le hr.1) (sub_nonneg.mpr hr.2.le)).trans hp.1
  change ‖pot S t * f t‖ ≤ B * -(gapWeight m t * f t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, gapWeight]
  split
  · rename_i hl
    have hy : 0 ≤ f t := h.1 (Or.inl hl)
    rw [abs_of_nonneg hy, neg_mul, neg_neg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hp.2.trans (mul_le_of_le_one_right (mul_nonneg hB hr.1) (sub_le_self _ hr.1))) hy
  · rename_i hl
    have hy : f t ≤ 0 := h.2 (not_lt.mp hl) hr.2.le
    rw [abs_of_nonpos hy, ← mul_neg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hB hr.2.le) (sub_nonneg.mpr hr.2.le))) (neg_nonneg.mpr hy)

private theorem scale_ceiling {m τ δ e R : ℝ} (hm : m ≤ τ) (ht : τ ≤ 1)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) (hdm : δ ≤ 1-m) (hδ : e ≤ R*δ) (hz : τ < 1 → e ≤ R*(τ-m)) :
    scaleSq m τ δ e ≤ (1+R) * scaleSq m τ δ 0 := by
  have hk : 0 ≤ 1 + R := by positivity
  have h1 := le_mul_of_one_le_left (sq_nonneg (Real.sqrt δ + (1-τ))) (show 1 ≤ 1+R by linarith)
  unfold scaleSq
  dsimp only
  split_ifs with hs
  · rw [add_zero, add_zero, mul_min_of_nonneg _ _ hk, mul_min_of_nonneg _ _ hk]
    refine min_le_min (min_le_min h1 ?_) ?_
    · linarith only [hz hs]
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith only [hδ]) (sub_nonneg.mpr ht)
  · have heq : τ = 1 := le_antisymm ht (not_lt.mp hs)
    rw [heq, sub_self, add_zero, Real.sq_sqrt hd, add_zero, mul_min_of_nonneg _ _ hk]
    refine le_min ((min_le_left _ _).trans (le_mul_of_one_le_left hd (by linarith))) ?_
    exact (min_le_left _ _).trans (hdm.trans (le_mul_of_one_le_left (sub_nonneg.mpr (hm.trans ht)) (by linarith)))

/-- The exact-variance rates still hold with a ceiling. The variance
restriction is needed only for a switch strictly before rank one. -/
theorem ceiling_rates {g h : ℝ → ℝ} {A B m τ δ η : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ) (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |g t - h t| ≤ 1)
    (hceil : τ < 1 → energy g ≤ energy h) (hd : deficit m g h ≤ δ)
    (hd0 : 0 ≤ δ) (hdm : δ ≤ 1-m) (hη : 0 < η) (hηm : η ≤ m) :
    let C := 20*(B/A)^2/η * (1+B/A)
    let L₂ := scaleSq m τ δ 0
    (∫ t, |g t - h t| ∂μ)^2 ≤ 16*C*L₂ ∧
    (∫ x, |changeQ g x - changeQ h x| ∂μ) ≤ C*L₂ ∧
    (∫ x, (changeQ g x - changeQ h x)^2 ∂μ)^2 ≤ 16*C^3*L₂^3 := by
  intro C L₂
  let e := |energy g - energy h|/A
  have hp := hA.trans_le hab
  have he : 0 ≤ e := div_nonneg (abs_nonneg _) hA.le
  have hv : |energy g - energy h| ≤ A*e := by
    unfold e
    rw [mul_div_cancel₀ _ hA.ne']
  have lower (hs : τ < 1) : e ≤ B/A * min δ ((τ-m)/4) := by
    unfold e
    rw [abs_of_nonpos (sub_nonpos.mpr (hceil hs)), neg_sub, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (ceiling_loss hg hh hA hab lo hi hm hmτ hs hsign hlimit hd hd0) hA.le
  have cost : e ≤ B/A*δ := by
    rcases ht.lt_or_eq with hs|hs
    · exact (lower hs).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    · subst τ
      unfold e
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (peak_loss hg hh hA hab lo hi hsign hd) hA.le
  have edge_cost (hs : τ < 1) : e ≤ B/A * (τ-m) :=
    (lower hs).trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (by linarith only [hmτ])) (by positivity))
  have sc := scale_ceiling hmτ ht (div_nonneg hp.le hA.le) hd0 hdm cost edge_cost
  obtain ⟨h1,h2,h3⟩ := joint_rates hg hh hA hab lo hi hm hmτ ht hsign hlimit
    he hv hd hd0 hη hηm (hmτ.trans ht)
  let D := 20*(B/A)^2/η
  have bound : D * scaleSq m τ δ e ≤ C*L₂ := by
    unfold C L₂
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left sc (by positivity)
  refine ⟨h1.trans ?_,h2.trans bound,h3.trans ?_⟩
  · rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left bound (by norm_num)
  · rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]
    have hlo : 0 ≤ D * scaleSq m τ δ e := (integral_nonneg (fun _ => abs_nonneg _)).trans h2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo bound 3) (by norm_num)

end Canc
