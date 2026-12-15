import WindowBlocks
import BandModel

/-!
# A primitive anchored at rank zero

The estimate at the split rank is stated for its square. A single
variance-preserving perturbation realizes this order on a plateau of
length at least η/2. Constants are not intended to be optimal.
-/
noncomputable section
open Set MeasureTheory Gram
namespace Canc

def anchored (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t, (Iio x).indicator f t ∂μ

variable {m τ A B η ρ δ : ℝ} {g h f a b : ℝ → ℝ}

private theorem area0 {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    (∫ t, block 0 r c t ∂μ) = min r 1 * c := by
  have hs : Ioc 0 r ∩ Ioc 0 1 = Ioc 0 (min r 1) := by
    ext t
    simp only [mem_inter_iff,mem_Ioc,le_min_iff]
    tauto
  rw [block,integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,measureReal_def,
    Measure.restrict_apply measurableSet_Ioc,hs,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (le_min hr zero_le_one)]

private theorem anchored_test (hg : Integrable g μ) (hh : Integrable h μ)
    (hA : 0 < A) (hab : A ≤ B)
    (lo : ∀ᵐ s ∂μ, 2*A ≤ g s + h s) (hi : ∀ᵐ s ∂μ, g s + h s ≤ 2*B)
    (hm : 0 < m) (hmτ : m ≤ τ) (_ht : τ ≤ 1)
    (hsign : ∀ᵐ t ∂μ, (t < m ∨ τ < t → 0 ≤ g t - h t) ∧
      (m ≤ t → t ≤ τ → g t - h t ≤ 0))
    (hlimit : ∀ᵐ t ∂μ, |g t - h t| ≤ 1)
    (hceil : τ < 1 → energy g ≤ energy h) (hd : deficit m g h ≤ δ)
    {r : ℝ} (hr : 0 ≤ r) :
    r * anchored (fun t => g t - h t) m ≤ δ + r^2 := by
  let S := fun t => g t + h t
  let F := fun t => g t - h t
  let D := if τ < 1 then adj S τ else 1
  have hf : Integrable F μ := hg.sub hh
  have hS : Integrable S μ := hg.add hh
  have hB := hA.le.trans hab
  have bound (hτ : τ < 1) : 0 < D ∧ D ≤ B := by
    rw [show D = adj S τ from if_pos hτ]
    have hb := adj_bounds hA hS lo hi (show τ ∈ Ico (0:ℝ) 1 from ⟨hm.le.trans hmτ,hτ⟩)
    exact ⟨(mul_pos hA (hm.trans_le hmτ)).trans_le hb.1,
      hb.2.trans (mul_le_of_le_one_right hB hτ.le)⟩
  let w := if τ < 1 then 1/D else 0
  have hw : 0 ≤ w := by
    unfold w
    split_ifs with hτ
    · exact div_nonneg zero_le_one (bound hτ).1.le
    · exact le_rfl
  have vp : w*(energy g - energy h) ≤ 0 := by
    by_cases hτ : τ < 1
    · exact mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr (hceil hτ))
    · rw [show w = 0 from if_neg hτ,zero_mul]
  have ip := test_integrable hf hB (pot_zero S)
    (fun _ hx _ hy => pot_lip hA hS lo hi hx hy)
  have ig := gap_integrable hf m
  have ib : Integrable (block 0 r r) μ := (integrable_const r).indicator measurableSet_Ioc
  have hh' : (∫ t, r * (Iio m).indicator F t ∂μ) ≤
      ∫ t, w*(pot S t * F t) - gapWeight m t * F t + block 0 r r t ∂μ := by
    refine integral_mono_ae ((hf.indicator measurableSet_Iio).const_mul _)
      (((ip.const_mul w).sub' ig).add'' ib) ?_
    have hu : ∀ᵐ t ∂μ, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    have hn : ∀ᵐ t ∂μ, t ≠ (1:ℝ) := by rw [ae_iff]; simp
    filter_upwards [hu,hn,hsign,hlimit] with t ht' hn' hs hy
    have hrk : t ∈ Ico (0:ℝ) 1 := ⟨ht'.1.le,ht'.2.lt_of_ne hn'⟩
    have hp := (pot_bounds hA hS lo hi (show t ∈ Icc (0:ℝ) 1 from ⟨ht'.1.le,ht'.2⟩)).1
    have h0 := (mul_nonneg (mul_nonneg hA.le ht'.1.le) (sub_nonneg.mpr ht'.2)).trans hp
    have hb : 0 ≤ block 0 r r t := by
      unfold block indicator
      split_ifs <;> simp [hr]
    by_cases hl : t < m
    · rw [indicator_of_mem (show t ∈ Iio m from hl),gapWeight,if_pos hl,neg_mul,
        sub_neg_eq_add]
      have hx : 0 ≤ F t := hs.1 (Or.inl hl)
      have hv := mul_nonneg hw (mul_nonneg h0 hx)
      rcases le_or_gt t r with htr | htr
      · rw [block,indicator_of_mem (show t ∈ Ioc 0 r from ⟨ht'.1,htr⟩)]
        have hz : F t ≤ 1 := (le_abs_self _).trans hy
        linarith only [hv,mul_nonneg ht'.1.le hx,mul_le_of_le_one_right hr hz]
      · linarith only [hv,hb,mul_le_mul_of_nonneg_right htr.le hx]
    rw [indicator_of_not_mem (show t ∉ Iio m from hl),mul_zero]
    refine add_nonneg ?_ hb
    by_cases hτ : τ < 1
    · have htau : τ ∈ Ico (0:ℝ) 1 := ⟨hm.le.trans hmτ,hτ⟩
      have bnd : 0 < adj S τ ∧ adj S τ ≤ B := by simpa only [D,if_pos hτ] using bound hτ
      have z := weight_point (y := F t) hA hab hm hmτ hτ hrk bnd.1 bnd.2 h0
        (fun _ h' => adj_lower hA hS lo hrk htau h') (adj_lower hA hS lo htau hrk) hs.1 hs.2
      rw [show w = 1 / adj S τ by simp [w,D,hτ],one_div,inv_mul_eq_div]
      have hnz : 0 ≤ near τ t :=
        le_min ht'.1.le (le_min (abs_nonneg _) (sub_nonneg.mpr ht'.2))
      have hq := sub_pos.mpr hτ
      exact le_trans (by positivity) z
    · have hz : F t ≤ 0 := hs.2 (not_lt.mp hl) (ht'.2.trans (not_lt.mp hτ))
      rw [show w = 0 from if_neg hτ,zero_mul,gapWeight,if_neg hl,zero_sub]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.2) hz)
  rw [integral_const_mul,integral_add ((ip.const_mul w).sub' ig) ib,
    integral_sub (ip.const_mul w) ig,integral_const_mul,area0 hr r] at hh'
  have hv : (∫ t, pot S t * F t ∂μ) = energy g - energy h := variance_identity hg hh
  rw [hv] at hh'
  have hδ : -(∫ t, gapWeight m t * F t ∂μ) ≤ δ := hd
  change r * (∫ t, (Iio m).indicator F t ∂μ) ≤ _
  linarith only [hh',vp,hδ,mul_le_mul_of_nonneg_right (min_le_left r 1) hr]


theorem anchored_mass (hf : Integrable f μ) (x : ℝ) :
    |anchored f x| ≤ ∫ t, |f t| ∂μ := by
  rw [anchored,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (hf.indicator measurableSet_Iio).norm hf.abs ?_)
  intro t
  change ‖(Iio x).indicator f t‖ ≤ |f t|
  rw [Real.norm_eq_abs]
  by_cases h : t ∈ Iio x
  · rw [indicator_of_mem h]
  · rw [indicator_of_not_mem h,abs_zero]
    exact abs_nonneg _

theorem anchored_center (hf : Integrable f μ) (x : ℝ) :
    anchored f x = changeQ f x - changeQ f 0 := by
  have hunit : ∀ᵐ t ∂μ, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hi (u : ℝ) : Integrable (fun t => step t u * f t) μ := by
    have hm : Measurable (fun t => step t u) :=
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const).sub (measurable_const.sub measurable_id)
    refine hf.bdd_mul' (c := 1) hm.aestronglyMeasurable ?_
    filter_upwards [hunit] with t ht
    obtain ⟨h₁,h₂⟩ := ht
    rw [step, Real.norm_eq_abs, abs_le]
    split_ifs <;> constructor <;> linarith
  change _ = (∫ t, step t x * f t ∂μ) - (∫ t, step t 0 * f t ∂μ)
  rw [← integral_sub (hi x) (hi 0),anchored]
  apply integral_congr_ae
  filter_upwards [hunit] with t ht
  simp only [indicator,mem_Iio,step,if_neg (not_lt.mpr ht.1.le)]
  split_ifs <;> ring

theorem anchored_sq_integrable (hf : Integrable f μ) :
    Integrable (fun x => (anchored f x)^2) μ := by
  have ha : Integrable (anchored f) μ := by
    have hh : anchored f = fun x => changeQ f x - changeQ f 0 := funext (anchored_center hf)
    rw [hh]
    exact (integrable_changeQ hf).sub' (integrable_const _)
  simp_rw [sq]
  exact ha.bdd_mul' ha.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact anchored_mass hf x))

namespace Band

/-- The split error is bounded simultaneously by a gap term and a
term that vanishes at the minimum variance. -/
theorem anchor_upper (H : Bounds a b A B) (hg : Fits a b g)
    (hη : 0 < η) (hm : η ≤ m) (hmt : m ≤ τ) (ht : τ ≤ 1)
    (hd : 0 ≤ δ) (hdm : δ ≤ 1-m)
    (hceil : τ < 1 → energy g ≤ energy (arc a b m τ))
    (hgap : score m (arc a b m τ) - score m g ≤ δ) :
    let C := 20*(B/A)^2/η * (1+B/A)
    let f := fun t => g t - arc a b m τ t
    0 ≤ anchored f m ∧ (anchored f m)^2 ≤ (4+16*C)*min δ (τ-m) := by
  intro C f
  have hh := H.left_fits.arc_fits H.right_fits m τ
  have hf : Integrable f μ := hg.1.sub hh.1
  have hu := H.sum_hi hg hh
  have hl := H.sum_lo hg hh
  have hs := lower_sign hg m τ
  have hlim := H.unit_diff hg hh
  rw [← deficit_score hg.1 hh.1] at hgap
  have hp : 0 ≤ anchored f m := by
    unfold anchored
    apply integral_nonneg_of_ae
    filter_upwards [hs] with t hx
    by_cases h : t ∈ Iio m
    · rw [indicator_of_mem h]
      exact hx.1 (Or.inl h)
    · rw [indicator_of_not_mem h]
      exact le_rfl
  have htest := anchored_test hg.1 hh.1 H.pos H.le hl hu (hη.trans_le hm) hmt ht
    hs hlim hceil hgap (div_nonneg hp (by norm_num : (0:ℝ) ≤ 2))
  have hd' : (anchored f m)^2 ≤ 4*δ := by
    change anchored f m/2 * anchored f m ≤ δ+(anchored f m/2)^2 at htest
    linarith only [htest]
  have hmass := (ceiling_rates hg.1 hh.1 H.pos H.le hl hu (hη.trans_le hm) hmt ht
    hs hlim hceil hgap hd hdm hη hm).1
  have hx := H.pos
  have hy := H.pos.trans_le H.le
  have hC : 0 ≤ C := by unfold C; positivity
  have hz : scaleSq m τ δ 0 ≤ τ-m := by
    unfold scaleSq
    dsimp only
    rw [add_zero]
    split_ifs
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  refine ⟨hp,?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 4+16*C)]
  refine le_min (hd'.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hd)) ?_
  have hab := anchored_mass hf m
  rw [abs_of_nonneg hp] at hab
  calc
    _ ≤ (∫ t, |f t| ∂μ)^2 := pow_le_pow_left₀ hp hab 2
    _ ≤ 16*C*scaleSq m τ δ 0 := hmass
    _ ≤ 16*C*(τ-m) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (sub_nonneg.mpr hmt)


private theorem plateau {u v x : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hx : u ≤ x) (hv : x ≤ v) :
    anchored (blocks 0 u v τ ρ (-ρ)) x = u*ρ := by
  have he := area0 hu ρ
  rw [min_eq_left hu'] at he
  rw [anchored, ← he]
  apply integral_congr_ae
  have hn : ∀ᵐ t ∂μ, t ≠ u := by rw [ae_iff]; simp
  filter_upwards [hn] with t ht
  by_cases h : t ∈ Iio x
  · have h' : t ∉ Ioc v τ := fun h' => not_lt_of_ge ((le_of_lt h).trans hv) h'.1
    rw [indicator_of_mem h,blocks]
    simp only [block,indicator_of_not_mem h',add_zero]
  · have h' : t ∉ Ioc 0 u := fun h' => h ((h'.2.lt_of_ne ht).trans_le hx)
    rw [indicator_of_not_mem h,block,indicator_of_not_mem h']

/-- A competitor at exactly the reference variance attains the lower
rate at the split and over the entire central plateau. -/
theorem anchor_lower (H : Bounds a b A B)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hw : ∀ᵐ t ∂μ, ρ ≤ b t - a t)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hm : η ≤ m) (hm' : m ≤ 1-η)
    (ht : τ ≤ 1) (hd : 0 < min δ (τ-m)) (hd' : δ ≤ η^2/4) :
    let k := min (min (1/2) (η/2)) (A/(16*B))
    let L₂ := ρ^2 * (k*Real.sqrt (A/B*η))^2 * min δ (τ-m)
    ∃ g, Fits a b g ∧ Within m A δ 0 g (arc a b m τ) ∧
      (∀ x ∈ Icc (η/2) m, L₂ ≤ (anchored (fun t => g t - arc a b m τ t) x)^2) ∧
      η/2 * L₂ ≤ ∫ x, (anchored (fun t => g t - arc a b m τ t) x)^2 ∂μ := by
  intro k L₂
  have hA := H.pos
  have hB := H.pos.trans_le H.le
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hkη : k ≤ η/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hkA : B*k ≤ A/16 := by
    have he := (le_div_iff₀ (by positivity : 0 < 16*B)).mp
      (show k ≤ A/(16*B) from min_le_right _ _)
    linarith only [he]
  have hτ : 1-(1-τ) = τ := by ring
  let h := arc a b m τ
  have Hm : BlockModel m (1-(1-τ)) ρ A B (addSum h) := by
    rw [hτ]
    exact lower_model H hw m τ
  have hmem := Hm.endpoint_blocks hA hB hρ.le hρ' hη hη' hm hm' (sub_nonneg.mpr ht)
    (by rwa [hτ] : 0 < min δ (1-(1-τ)-m)) hd' (le_refl (0:ℝ)) hk hk' hkη hkA le_rfl
  rw [hτ] at hmem
  obtain ⟨u,v,hu,hu',hv,hlen,hf⟩ := hmem
  let f := blocks 0 u v τ ρ (-ρ)
  let g := fun t => h t + f t
  have hg : Fits a b g := add_fits H hw hf.1
  have hh : Fits a b h := H.left_fits.arc_fits H.right_fits m τ
  have hdiff : f = fun t => g t - h t := by funext t; unfold g; ring
  have hdef : -(∫ t, gapWeight m t * f t ∂μ) ∈ Icc 0 δ := hf.2.1
  have hvar : |∫ t, pot (fun s => g s + h s) t * f t ∂μ| ≤ A*0 := hf.2.2
  rw [hdiff,variance_identity hg.1 hh.1] at hvar
  have hplate (x : ℝ) (hx : x ∈ Icc (η/2) m) : L₂ ≤ (anchored f x)^2 := by
    unfold f
    rw [plateau hu (by linarith) (hu'.trans hx.1) (hx.2.trans hv),mul_pow,mul_comm (u^2)]
    unfold L₂
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlen (sq_nonneg _)
  refine ⟨g,hg,⟨?_,hvar⟩,?_,?_⟩
  · rw [hdiff] at hdef
    rw [← deficit_score hg.1 hh.1]
    exact hdef
  · rw [hdiff] at hplate
    exact hplate
  · change η/2 * L₂ ≤ ∫ x, (anchored (fun t => g t - h t) x)^2 ∂μ
    rw [← hdiff]
    have hl2 : 0 ≤ L₂ := by unfold L₂; positivity
    refine (mul_le_mul_of_nonneg_right (show η/2 ≤ m-η/2 by linarith) hl2).trans ?_
    exact window_floor (anchored_sq_integrable (f := f) hf.1.1)
      (by positivity) (by linarith) (by linarith) (fun _ => sq_nonneg _)
      (fun x hx => hplate x ⟨hx.1.le,hx.2⟩)

end Band
end Canc
