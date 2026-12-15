import CancRates

/-!
# Lower bounds from a constant change of slope

Any feasible constant change on a rank interval gives simultaneous lower
bounds for the slope mass and for both centered moments. Four local
interval constructions suffice at every pair of tolerances, including
the endpoint and peak regimes. The feasibility hypotheses are explicit.
-/

noncomputable section
open MeasureTheory Set Gram
namespace Canc

/-- A feasible perturbation with a constant slope on one interval.
The lower bound T is for the squared length of the interval. -/
def Window (S : Set (ℝ → ℝ)) (ρ T : ℝ) : Prop :=
  ∃ f ∈ S, Integrable f μ ∧ ∃ a b c : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    ρ ≤ |c| ∧ T ≤ (b-a)^2 ∧ ∀ᵐ t ∂μ, t ∈ Ioc a b → f t = c

theorem Window.weaken {S : Set (ℝ → ℝ)} {ρ T ρ' T' : ℝ} (h : Window S ρ T)
    (hρ : ρ' ≤ ρ) (hT : T' ≤ T) : Window S ρ' T' := by
  obtain ⟨f,hf,hi,a,b,c,ha,hab,hb,hc,ht,hconst⟩ := h
  exact ⟨f,hf,hi,a,b,c,ha,hab,hb,hρ.trans hc,hT.trans ht,hconst⟩

private theorem window_int_step {f : ℝ → ℝ} (hf : Integrable f μ) (x : ℝ) :
    Integrable (fun t => step t x * f t) μ := by
  have hm : Measurable (fun t => step t x) :=
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const).sub (measurable_const.sub measurable_id)
  refine hf.bdd_mul' (c := 1) hm.aestronglyMeasurable ?_
  have hunit : ∀ᵐ t ∂μ, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hunit] with t ht
  obtain ⟨a,b⟩ := ht
  rw [step, Real.norm_eq_abs, abs_le]
  split_ifs <;> constructor <;> linarith

private theorem window_piece {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (c : ℝ) :
    (∫ x, (Ioc a b).indicator (fun _ => c) x ∂μ) = (b-a)*c := by
  have hs : Ioc a b ⊆ Ioc (0 : ℝ) 1 := fun _ hx => ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hs,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The centered primitive is affine on every interval of constant slope. -/
theorem window_increment {f : ℝ → ℝ} {a b c x y : ℝ} (hf : Integrable f μ)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : ∀ᵐ t ∂μ, t ∈ Ioc a b → f t = c)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    changeQ f y - changeQ f x = (y-x)*c := by
  change (∫ t, step t y * f t ∂μ) - (∫ t, step t x * f t ∂μ) = _
  rw [← integral_sub (window_int_step hf y) (window_int_step hf x),
    ← window_piece (ha.trans hax) hxy (hyb.trans hb)]
  apply integral_congr_ae
  have hn (z : ℝ) : ∀ᵐ t ∂μ, t ≠ z := by rw [ae_iff]; simp
  filter_upwards [hc, hn x, hn y] with t ht htx hty
  by_cases h : t ∈ Ioc x y
  · have hty' := h.2.lt_of_ne hty
    rw [indicator_of_mem h, ht ⟨hax.trans_lt h.1, h.2.trans hyb⟩, step, step,
      if_pos hty', if_neg (not_lt.mpr h.1.le)]
    ring
  rw [indicator_of_not_mem h, step, step]
  rcases lt_or_gt_of_ne htx with h₁ | h₁
  · rw [if_pos (h₁.trans_le hxy), if_pos h₁, sub_self]
  · have hh : ¬ t < y := fun h' => h ⟨h₁,h'.le⟩
    rw [if_neg hh, if_neg (not_lt.mpr h₁.le), sub_self]

theorem window_floor {F : ℝ → ℝ} {a b s : ℝ} (hi : Integrable F μ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h0 : ∀ x, 0 ≤ F x)
    (hs : ∀ x ∈ Ioc a b, s ≤ F x) :
    (b-a)*s ≤ ∫ x, F x ∂μ := by
  rw [← window_piece ha hab hb]
  refine integral_mono ((integrable_const s).indicator measurableSet_Ioc) hi ?_
  intro x
  by_cases h : x ∈ Ioc a b
  · rw [indicator_of_mem h]
    exact hs x h
  · rw [indicator_of_not_mem h]
    exact h0 x

theorem window_quarter {F : ℝ → ℝ} {a b r : ℝ} (hab : a ≤ b) (hr : 0 ≤ r)
    (hd : ∀ x y, a ≤ x → x ≤ y → y ≤ b → |F y - F x| = (y-x)*r) :
    ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ v-u = (b-a)/4 ∧
      ∀ x ∈ Ioc u v, (b-a)*r/4 ≤ |F x| := by
  have htri (x y : ℝ) : |F y| ≤ |F y-F x| + |F x| := by
    simpa only [sub_zero] using abs_sub_le (F y) (F x) 0
  have hdiff : (b-a)*r ≤ |F b| + |F a| := by
    rw [← hd a b le_rfl hab le_rfl]
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (F b) 0 (F a)
  by_cases h : (b-a)*r/2 ≤ |F a|
  · refine ⟨a, a+(b-a)/4, le_rfl, by linarith, by linarith, by ring, ?_⟩
    intro x hx
    have hh := htri x a
    rw [abs_sub_comm, hd a x le_rfl hx.1.le (by linarith only [hx.2,hab])] at hh
    linarith only [hh,h,mul_le_mul_of_nonneg_right hx.2 hr]
  · refine ⟨b-(b-a)/4, b, by linarith, by linarith, le_rfl, by ring, ?_⟩
    intro x hx
    have hh := htri x b
    rw [hd x b (by linarith only [hx.1,hab]) hx.2 le_rfl] at hh
    linarith only [hh,hdiff,not_le.mp h,mul_le_mul_of_nonneg_right hx.1.le hr]

/-- A single competitor realizes all three lower estimates. The last
quantity is the fourth power of the centered L² norm, as in joint_rates. -/
theorem Window.moments {S : Set (ℝ → ℝ)} {ρ T : ℝ} (hw : Window S ρ T)
    (hr : 0 ≤ ρ) (hT : 0 ≤ T) :
    ∃ f ∈ S, Integrable f μ ∧
      ρ^2*T ≤ (∫ t, |f t| ∂μ)^2 ∧
      ρ*T/16 ≤ (∫ x, |changeQ f x| ∂μ) ∧
      ρ^4*T^3/4096 ≤ (∫ x, (changeQ f x)^2 ∂μ)^2 := by
  obtain ⟨f,hf,hi,a,b,c,ha,hab,hb,hc,ht,hconst⟩ := hw
  have hlen := sub_nonneg.mpr hab
  have hm : (b-a)*ρ ≤ ∫ t, |f t| ∂μ := by
    rw [← window_piece ha hab hb]
    refine integral_mono_ae ((integrable_const ρ).indicator measurableSet_Ioc) hi.abs ?_
    filter_upwards [hconst] with t h
    by_cases hh : t ∈ Ioc a b
    · rw [indicator_of_mem hh, h hh]
      exact hc
    · rw [indicator_of_not_mem hh]
      exact abs_nonneg _
  have hdiff (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      |changeQ f y - changeQ f x| = (y-x)*|c| := by
    rw [window_increment hi ha hb hconst hx hxy hy, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
  obtain ⟨u,v,hu,huv,hv,hsize,hbig⟩ := window_quarter hab (abs_nonneg c) hdiff
  have hbig' (x : ℝ) (hx : x ∈ Ioc u v) : (b-a)*ρ/4 ≤ |changeQ f x| :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_left hc hlen]) (hbig x hx)
  have h₁ := window_floor (integrable_changeQ hi).abs (ha.trans hu) huv (hv.trans hb)
    (fun _ => abs_nonneg _) hbig'
  have h₂ := window_floor (s := ((b-a)*ρ/4)^2) (integrable_changeQ_sq hi)
    (ha.trans hu) huv (hv.trans hb) (fun _ => sq_nonneg _) (by
      intro x hx
      rw [← sq_abs (changeQ f x)]
      exact pow_le_pow_left₀ (by positivity) (hbig' x hx) 2)
  rw [hsize] at h₁ h₂
  refine ⟨f,hf,hi,?_,?_,?_⟩
  · calc
      _ ≤ ρ^2*(b-a)^2 := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = ((b-a)*ρ)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hm 2
  · linarith only [h₁,mul_le_mul_of_nonneg_left ht hr]
  · calc
      _ ≤ ρ^4*((b-a)^2)^3/4096 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT ht 3) (by positivity)) (by norm_num)
      _ = ((b-a)/4 * ((b-a)*ρ/4)^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h₂ 2


/-- A quantitative alternative for the four constructions. The first
clause covers the peak and also includes the degenerate zero-budget case.
When the switch is close to the peak, a comparison of δ with q² selects
the remaining regimes. -/
theorem lower_alternative {η m τ δ e : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1) (hm : m ≤ 1-η) (ht : τ ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ η/2) (he : 0 ≤ e) :
    let q := 1-τ
    let K := η/4 * scaleSq m τ δ e
    K ≤ min δ (τ-m) ∨
    (η/2 ≤ q ∧ K ≤ e) ∨
    (0 < q ∧ q < η/2 ∧ δ < q^2 ∧
      (K ≤ min (q^2) (δ/q) ∨ K ≤ min (q^2) (e/q))) := by
  intro q K
  let L := scaleSq m τ δ e
  have hq : 0 ≤ q := sub_nonneg.mpr ht
  have hD : L ≤ min ((Real.sqrt δ + q)^2) (τ-m+e) := by
    unfold L scaleSq
    dsimp only
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hL : L ≤ (Real.sqrt δ+q)^2 := hD.trans (min_le_left _ _)
  have hZ : L ≤ τ-m+e := hD.trans (min_le_right _ _)
  have hF (h : 0 < q) : L ≤ (δ+e)/q := by
    unfold L scaleSq
    dsimp only
    rw [if_pos (show τ < 1 from sub_pos.mp h)]
    exact min_le_right _ _
  have hK (x : ℝ) (hx : 0 ≤ x) (hx' : L ≤ 4*x) : K ≤ x := by
    change η/4 * L ≤ x
    linarith only [mul_le_mul_of_nonneg_left hx' hη.le,
      mul_le_mul_of_nonneg_right hη' hx]
  rcases le_or_gt (η/2) q with hf | hn
  · have hq' : 0 < q := lt_of_lt_of_le (by positivity : 0 < η/2) hf
    by_cases h : K ≤ e
    · exact Or.inr (Or.inl ⟨hf,h⟩)
    left
    have hl : 0 < L := by
      apply lt_of_not_ge
      intro hh
      exact h (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ η/4) hh) he)
    refine le_min ?_ ?_
    · have hs := (le_div_iff₀ hq').mp (hF hq')
      change ¬ η/4 * L ≤ e at h
      change η/4 * L ≤ δ
      have h₁ : L * (η/2) ≤ δ+e := (mul_le_mul_of_nonneg_left hf hl.le).trans hs
      linarith only [h₁,not_le.mp h]
    · change ¬ η/4 * L ≤ e at h
      change η/4 * L ≤ τ-m
      linarith only [hZ,not_le.mp h,mul_le_mul_of_nonneg_right hη' hl.le,hl]
  have hz : δ ≤ τ-m := by unfold q at hn; linarith
  rcases le_or_gt (q^2) δ with hdq | hqd
  · have hs : q ≤ Real.sqrt δ :=
      le_of_sq_le_sq (by rw [Real.sq_sqrt hd]; exact hdq) (Real.sqrt_nonneg _)
    have hu := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg δ) hq)
      (add_le_add (le_refl (Real.sqrt δ)) hs) 2
    left
    rw [min_eq_left hz]
    exact hK δ hd (by linarith only [hL,hu,Real.sq_sqrt hd])
  have hq' : 0 < q := by
    apply lt_of_not_ge
    intro h
    have hzq := le_antisymm h hq
    have hz' : δ < q^2 := hqd
    rw [hzq] at hz'
    linarith only [hz',hd]
  have hs : Real.sqrt δ ≤ q := le_of_sq_le_sq (by rw [Real.sq_sqrt hd]; exact hqd.le) hq
  have hu := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg δ) hq)
    (add_le_add hs (le_refl q)) 2
  have hcap : K ≤ q^2 := hK _ (sq_nonneg _) (by linarith only [hL,hu])
  have hf := hF hq'
  rw [add_div] at hf
  refine Or.inr (Or.inr ⟨hq',hn,hqd,?_⟩)
  rcases le_total (e/q) (δ/q) with h | h
  · have hp := div_nonneg hd hq
    exact Or.inl (le_min hcap (hK _ hp (by linarith only [hf,h,hp])))
  · have hp := div_nonneg he hq
    exact Or.inr (le_min hcap (hK _ hp (by linarith only [hf,h,hp])))

/-- Assemble the lower bounds for arbitrary feasible slope differences S.
Only genuine positive perturbations have to be supplied. The zero interval
can always be supplied by the reference slope. -/
theorem lower_window {η m τ δ e C ρ : ℝ} {S : Set (ℝ → ℝ)}
    (hη : 0 < η) (hη' : η ≤ 1) (hm : m ≤ 1-η) (ht : τ ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ η/2) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hzero : (fun _ : ℝ => (0:ℝ)) ∈ S)
    (hEnd : 0 < min δ (τ-m) → Window S ρ (C * min δ (τ-m)))
    (hSwitch : 0 < 1-τ → 1-τ < η/2 → 0 < δ → δ < (1-τ)^2 →
      Window S ρ (C * min ((1-τ)^2) (δ/(1-τ))))
    (hFar : η/2 ≤ 1-τ → 0 < e → Window S ρ (C * e))
    (hNear : 0 < 1-τ → 1-τ < η/2 → 0 < e →
      Window S ρ (C * min ((1-τ)^2) (e/(1-τ)))) :
    Window S ρ (C * (η/4 * scaleSq m τ δ e)) := by
  let K := η/4 * scaleSq m τ δ e
  by_cases hK : 0 < K
  · have reduce (x : ℝ) (hx : K ≤ x) (hw : Window S ρ (C*x)) :
        Window S ρ (C*K) := hw.weaken le_rfl (mul_le_mul_of_nonneg_left hx hC)
    rcases lower_alternative hη hη' hm ht hd hd' he with ha | ⟨hq,hb⟩ | ⟨hq,hn,hδ,hc⟩
    · exact reduce _ ha (hEnd (hK.trans_le ha))
    · exact reduce _ hb (hFar hq (hK.trans_le hb))
    · rcases hc with hs | hg
      · have hh := (hK.trans_le hs).trans_le (min_le_right _ _)
        have hp : 0 < δ := by
          have hx := (lt_div_iff₀ hq).mp hh
          rwa [zero_mul] at hx
        exact reduce _ hs (hSwitch hq hn hp hδ)
      · have hh := (hK.trans_le hg).trans_le (min_le_right _ _)
        have hp : 0 < e := by
          have hx := (lt_div_iff₀ hq).mp hh
          rwa [zero_mul] at hx
        exact reduce _ hg (hNear hq hn hp)
  · refine ⟨_,hzero,integrable_const _,0,0,ρ,le_rfl,le_rfl,zero_le_one,le_abs_self _,?_,?_⟩
    · exact (mul_nonpos_of_nonneg_of_nonpos hC (not_lt.mp hK)).trans (sq_nonneg _)
    · exact Filter.Eventually.of_forall fun _ h => (not_lt_of_ge h.2 h.1).elim

/-- The lower rates in the same moment coordinates as joint_rates. -/
theorem lower_rates {η m τ δ e C ρ : ℝ} {S : Set (ℝ → ℝ)}
    (hη : 0 < η) (hη' : η ≤ 1) (hm : m ≤ 1-η) (hmt : m ≤ τ) (ht : τ ≤ 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ η/2) (he : 0 ≤ e) (hC : 0 ≤ C) (hr : 0 ≤ ρ)
    (hzero : (fun _ : ℝ => (0:ℝ)) ∈ S)
    (hEnd : 0 < min δ (τ-m) → Window S ρ (C * min δ (τ-m)))
    (hSwitch : 0 < 1-τ → 1-τ < η/2 → 0 < δ → δ < (1-τ)^2 →
      Window S ρ (C * min ((1-τ)^2) (δ/(1-τ))))
    (hFar : η/2 ≤ 1-τ → 0 < e → Window S ρ (C * e))
    (hNear : 0 < 1-τ → 1-τ < η/2 → 0 < e →
      Window S ρ (C * min ((1-τ)^2) (e/(1-τ)))) :
    let T := C * (η/4 * scaleSq m τ δ e)
    ∃ f ∈ S, Integrable f μ ∧
      ρ^2*T ≤ (∫ t, |f t| ∂μ)^2 ∧
      ρ*T/16 ≤ (∫ x, |changeQ f x| ∂μ) ∧
      ρ^4*T^3/4096 ≤ (∫ x, (changeQ f x)^2 ∂μ)^2 := by
  intro T
  have hL : 0 ≤ scaleSq m τ δ e := by
    unfold scaleSq
    dsimp only
    have hz := sub_nonneg.mpr hmt
    have hq := sub_nonneg.mpr ht
    split_ifs <;> exact by positivity
  exact (lower_window hη hη' hm ht hd hd' he hC hzero hEnd hSwitch hFar hNear).moments hr
    (by positivity)

end Canc

