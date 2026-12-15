import BlockModel
import GapBudget
import BlockLip

/-!
# Geometric realizations of the four lower windows

Work with the normalized difference of the oriented slopes. In each case
two interval indicators change the slope by at most the common width ρ.
Integrate the actual gap and variance pairings. The target rank is
τ = 1-q for all four constructions.
-/

noncomputable section
open Set MeasureTheory Gram Roots
namespace Canc

variable {m τ ρ A B a b c d σ q l η δ e K : ℝ}
variable {T : (ℝ → ℝ) → ℝ → ℝ}

private theorem intBlock (a b c : ℝ) : Integrable (block a b c) μ :=
  (integrable_const c).indicator measurableSet_Ioc

private theorem blockPair (hr : 0 ≤ ρ) 
    (h₁ : b ≤ m ∨ τ ≤ a) (hd : b ≤ c ∨ d ≤ a)
    (h₂ : (τ ≤ c ∧ σ = ρ) ∨ (m ≤ c ∧ d ≤ τ ∧ σ = -ρ)) :
    AdmissibleBlock m τ ρ (blocks a b c d ρ σ) := by
  refine ⟨(intBlock a b ρ).add'' (intBlock c d σ),Filter.Eventually.of_forall ?_⟩
  intro t
  unfold blocks block
  by_cases h : t ∈ Ioc a b
  · have hn : t ∉ Ioc c d := by
      intro hh
      rcases hd with hd | hd
      · exact not_lt_of_ge (h.2.trans hd) hh.1
      · exact not_lt_of_ge (hh.2.trans hd) h.1
    rw [indicator_of_mem h, indicator_of_not_mem hn, add_zero, abs_of_nonneg hr]
    refine ⟨le_rfl,fun _ => hr,?_⟩
    intro hm ht
    rcases h₁ with hs | hs
    · exact (not_lt_of_ge (h.2.trans hs) hm).elim
    · exact (not_lt_of_ge (ht.trans hs) h.1).elim
  rw [indicator_of_not_mem h, zero_add]
  by_cases hh : t ∈ Ioc c d
  · rw [indicator_of_mem hh]
    rcases h₂ with ⟨ht,rfl⟩ | ⟨ha,hb,rfl⟩
    · rw [abs_of_nonneg hr]
      exact ⟨le_rfl,fun _ => hr,fun _ ht' => (not_lt_of_ge (ht'.trans ht) hh.1).elim⟩
    · rw [abs_neg, abs_of_nonneg hr]
      refine ⟨le_rfl,?_,fun _ _ => neg_nonpos.mpr hr⟩
      rintro (h' | h')
      · exact (not_lt_of_ge (h'.trans ha) hh.1).elim
      · exact (not_lt_of_ge (hh.2.trans hb) h').elim
  rw [indicator_of_not_mem hh,abs_zero]
  exact ⟨hr,fun _ => le_rfl,fun _ _ => le_rfl⟩

private theorem makeWindow {U : Set (ℝ → ℝ)}
    (h : blocks a b c d ρ σ ∈ U) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hd : b ≤ c ∨ d ≤ a) (hK : K ≤ (b-a)^2) :
    Window U ρ K := by
  refine ⟨_,h,(intBlock a b ρ).add'' (intBlock c d σ),a,b,ρ,ha,hab,hb,
    le_abs_self _,hK,Filter.Eventually.of_forall ?_⟩
  intro t ht
  have hn : t ∉ Ioc c d := by
    intro hx
    rcases hd with h' | h'
    · exact not_lt_of_ge (ht.2.trans h') hx.1
    · exact not_lt_of_ge (hx.2.trans h') ht.1
  rw [blocks, block, block, indicator_of_mem ht, indicator_of_not_mem hn,add_zero]

private theorem block_integral (F : ℝ → ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (r : ℝ) :
    (∫ t, F t * block a b r t ∂μ) = r * ∫ t in a..b, F t := by
  have he : (fun t => F t * block a b r t) = (Ioc a b).indicator (fun t => r*F t) := by
    funext t
    by_cases h : t ∈ Ioc a b
    · rw [block,indicator_of_mem h,indicator_of_mem h,mul_comm]
    · rw [block,indicator_of_not_mem h,indicator_of_not_mem h,mul_zero]
  rw [he,integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab, μ,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left
      (Ioc_subset_Ioc ha hb),integral_const_mul]

private theorem blocks_energy {V : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hV : Roots.Band A B V)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) (r s : ℝ) :
    (∫ t, pot V t * blocks a b c d r s t ∂μ) = r*mass V a b + s*mass V c d := by
  have aux (i j k : ℝ) : Integrable (fun t => pot V t * block i j k t) μ :=
    test_integrable (intBlock i j k) hB (pot_zero V)
      (fun _ hx _ hy => pot_lip hA hV.integrable hV.lo hV.hi hx hy)
  simp_rw [blocks, mul_add]
  rw [integral_add (aux a b r) (aux c d s),block_integral _ ha hab hb,
    block_integral _ hc hcd hd]
  rfl

private theorem gap_block (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (m r : ℝ)
    (u v : ℝ) (hh : ∀ t, t ≠ m → t ∈ Ioc a b → gapWeight m t = u*t+v) :
    (∫ t, gapWeight m t * block a b r t ∂μ) =
      r*((u/2*b^2+v*b)-(u/2*a^2+v*a)) := by
  have he : (∫ t, gapWeight m t * block a b r t ∂μ) =
      ∫ t, (u*t+v) * block a b r t ∂μ := by
    apply integral_congr_ae
    have hn : ∀ᵐ t ∂μ, t ≠ m := by rw [ae_iff]; simp
    filter_upwards [hn] with t ht
    by_cases h : t ∈ Ioc a b
    · rw [hh t ht h]
    · rw [block,indicator_of_not_mem h,mul_zero,mul_zero]
  rw [he,block_integral (fun t => u*t+v) ha hab hb]
  congr 1
  have hF : Continuous (fun t : ℝ => u*t+v) :=
    (continuous_const.mul continuous_id).add continuous_const
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => u/2*x^2+v*x) ?_
    (hF.intervalIntegrable a b)
  intro x _
  convert (((hasDerivAt_pow 2 x).const_mul (u/2)).add
    ((hasDerivAt_id' x).const_mul v)) using 1
  norm_num
  ring

private theorem gap_start (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : b ≤ m) (r : ℝ) :
    (∫ t, gapWeight m t * block 0 b r t ∂μ) = -r*b^2/2 := by
  rw [gap_block le_rfl hb hb' m r (-1) 0 (by
    intro t h ht
    rw [gapWeight,if_pos ((ht.2.trans hm).lt_of_ne h)]
    ring)]
  ring

private theorem gap_right (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hm : m ≤ a) (r : ℝ) :
    (∫ t, gapWeight m t * block a b r t ∂μ) = r*((b-a)-(b^2-a^2)/2) := by
  rw [gap_block ha hab hb m r (-1) 1 (by
    intro t _ ht
    rw [gapWeight,if_neg (not_lt.mpr (hm.trans ht.1.le))]
    ring)]
  ring

private theorem sum_gap (m a b c d r s : ℝ) :
    (∫ t, gapWeight m t * blocks a b c d r s t ∂μ) =
      (∫ t, gapWeight m t * block a b r t ∂μ) +
      ∫ t, gapWeight m t * block c d s t ∂μ := by
  simp_rw [blocks,mul_add]
  exact integral_add (gap_integrable (intBlock a b r) _) (gap_integrable (intBlock c d s) _)


private theorem rescale_cost {x y : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hx : 0 ≤ x) (hy : x ≤ y) : |ρ*x| ≤ y := by
  rw [abs_of_nonneg (mul_nonneg hr hx)]
  exact (mul_le_of_le_one_left hx hr').trans hy

/-- At separated switches transfer equal gap weight between the first
and the last part of the rank interval. -/
theorem BlockModel.far_window (H : BlockModel m (1-q) ρ A B T)
    (hA : 0 < A) (hB : 0 < B) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hm : η ≤ m) (hmt : m ≤ 1-q)
    (hd : 0 ≤ δ) (he : 0 < e) (he' : e ≤ η^2/4) (hfar : η/2 ≤ q)
    (hc : 0 < K) (hc' : K ≤ 1) (hsm : 2*B*K ≤ A) :
    Window (BlockSet m (1-q) ρ A δ e T) ρ (K*e) := by
  obtain ⟨w,hw,hw',hlen,hcost⟩ := far_lengths hB.le hη he he' hc hc' hsm
  have hwq := hw'.trans hfar
  let y := q - Real.sqrt (q^2-w^2)
  have hwid : 0 ≤ y ∧ y ≤ q ∧ q*y-y^2/2 = w^2/2 := far_width hw.le hwq
  obtain ⟨hy,hy',hgap⟩ := hwid
  have hwm : w ≤ m := by linarith
  have hu : w ≤ 1/2 := by linarith
  have hu' : w ≤ 1 := by linarith
  have hq : q ≤ 1 := by linarith
  have hq' : 0 ≤ 1-q := sub_nonneg.mpr hq
  have hqy : 1-q ≤ 1-q+y := le_add_of_nonneg_right hy
  have htop : 1-q+y ≤ 1 := by linarith only [hy']
  let f := blocks 0 w (1-q) (1-q+y) ρ ρ
  have hf : AdmissibleBlock m (1-q) ρ f :=
    blockPair hr (Or.inl hwm) (Or.inl (hwm.trans hmt)) (Or.inl ⟨le_rfl,rfl⟩)
  have hv := H.band f hf
  have hsum : 0 ≤ mass (T f) 0 w + mass (T f) (1-q) (1-q+y) ∧
      mass (T f) 0 w + mass (T f) (1-q) (1-q+y) ≤ B*w^2 :=
    (far_budget hA hB.le hv hw.le hu hwq hq).2.2.2
  have hmem : f ∈ BlockSet m (1-q) ρ A δ e T := by
    refine ⟨hf,?_,?_⟩
    · unfold f
      rw [sum_gap,gap_start hw.le hu' hwm,gap_right hq' hqy htop hmt]
      constructor <;> linarith only [hd,congrArg (fun v : ℝ => ρ*v) hgap]
    · rw [blocks_energy hA hB.le hv le_rfl hw.le hu' hq' hqy htop ρ ρ,← mul_add]
      exact rescale_cost hr hr' hsum.1 (hsum.2.trans hcost)
  exact makeWindow hmem le_rfl hw.le hu' (Or.inl (hwm.trans hmt)) (by rwa [sub_zero])

/-- At a switch near rank one, a balanced transfer straddles the switch. -/
theorem BlockModel.near_window (H : BlockModel m (1-q) ρ A B T)
    (hA : 0 < A) (hB : 0 < B) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1-η) (hd : 0 ≤ δ) (he : 0 < e)
    (hq : 0 < q) (hnear : q < η/2)
    (hc : 0 < K) (hc' : K ≤ 1) (hsm : 2*B*K ≤ A) :
    Window (BlockSet m (1-q) ρ A δ e T) ρ (K*min (q^2) (e/q)) := by
  obtain ⟨w,hw,hwq,hlen,hcost⟩ := near_lengths hB.le he hc hc' hq hsm
  let y := Real.sqrt (q^2+2*q*w-w^2)-q
  have hwid : 0 ≤ y ∧ y ≤ w ∧ q*y+y^2/2 = q*w-w^2/2 := near_width hw.le hwq
  obtain ⟨hy,hy',hgap⟩ := hwid
  have hfit : w ≤ 1-q := by linarith
  have hm'': m ≤ 1-q-y := by linarith only [hm',hnear,hy',hwq]
  have hq' : 0 ≤ 1-q := hw.le.trans hfit
  have ht : 1-q ≤ 1 := sub_le_self _ hq.le
  have hqy : 1-q-y ≤ 1-q := sub_le_self _ hy
  have hqw : 1-q ≤ 1-q+w := le_add_of_nonneg_right hw.le
  have htop : 1-q+w ≤ 1 := by linarith
  let f := blocks (1-q) (1-q+w) (1-q-y) (1-q) ρ (-ρ)
  have hf : AdmissibleBlock m (1-q) ρ f :=
    blockPair hr (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr ⟨hm'',le_rfl,rfl⟩)
  have hv := H.band f hf
  have hsum : 0 ≤ mass (T f) (1-q) (1-q+w) - mass (T f) (1-q-y) (1-q) ∧
      mass (T f) (1-q) (1-q+w) - mass (T f) (1-q-y) (1-q) ≤ 2*B*q*w^2 :=
    (near_budget hA hB.le hv hw.le hwq hq hfit).2.2.2
  have hmem : f ∈ BlockSet m (1-q) ρ A δ e T := by
    refine ⟨hf,?_,?_⟩
    · unfold f
      rw [sum_gap, gap_right hq' hqw htop (hm''.trans hqy),
        gap_right (hm.trans hm'') hqy ht hm'']
      constructor <;> linarith only [hd,congrArg (fun v : ℝ => ρ*v) hgap]
    · rw [blocks_energy hA hB.le hv hq' hqw htop (hm.trans hm'') hqy ht ρ (-ρ),
        neg_mul, ← sub_eq_add_neg, ← mul_sub]
      exact rescale_cost hr hr' hsum.1 (hsum.2.trans hcost)
  exact makeWindow hmem hq' hqw htop (Or.inr le_rfl) (by rwa [add_sub_cancel_left])


/-- Match variance by varying the width near rank zero. The bound on
the first interval is a consequence of the signed root condition. -/
theorem BlockModel.endpoint_blocks {k : ℝ} (H : BlockModel m (1-q) ρ A B T)
    (hA : 0 < A) (hB : 0 < B) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hm : η ≤ m) (hm' : m ≤ 1-η)
    (hq : 0 ≤ q) (hd : 0 < min δ (1-q-m)) (hd' : δ ≤ η^2/4) (he : 0 ≤ e)
    (hk : 0 < k) (hk' : k ≤ 1/2) (hkη : k ≤ η/2) (hkA : B*k ≤ A/16)
    (hK : K ≤ (k*Real.sqrt (A/B*η))^2) :
    ∃ u v : ℝ, 0 ≤ u ∧ u ≤ η/2 ∧ m ≤ v ∧ K*min δ (1-q-m) ≤ u^2 ∧
      blocks 0 u v (1-q) ρ (-ρ) ∈ BlockSet m (1-q) ρ A δ e T := by
  obtain ⟨s,w,hs,hs',hss,hw,hmw,hlen⟩ := endpoint_lengths hη (by linarith) hm' hq hd
    ((min_le_left _ _).trans hd') (min_le_right _ _) hk hk' hkη
  have hs1 : s ≤ 1 := by linarith
  have hw0 := hη.le.trans (hm.trans hmw)
  have ht : 1-q ≤ 1 := sub_le_self _ hq
  let F := fun x : ℝ => blocks 0 (x*s) (1-q-w) (1-q) ρ (-ρ)
  have hxm (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : x*s ≤ m :=
    (mul_le_of_le_one_left hs.le hx.2).trans (by linarith)
  have hf (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : AdmissibleBlock m (1-q) ρ (F x) :=
    blockPair hr (Or.inl (hxm x hx)) (Or.inl ((hxm x hx).trans hmw))
      (Or.inr ⟨hmw,le_rfl,rfl⟩)
  have hv (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) := H.band (F x) (hf x hx)
  have hc := endpoint_continuous (fun x => T (F x)) hA hB hs hs1 hq hw.le hw0 hv
    (mul_nonneg hr hs.le) (endpoint_lip H hs hs1 hr)
  obtain ⟨x,hx,hroot,hsize,hgap⟩ := endpoint_root (fun x => T (F x))
    hA hB hs (by linarith) hq hη (hm.trans hmw) hk hk' hkA hlen hv hc
  have hx0 := mul_nonneg hx.1 hs.le
  have hx1 := (mul_le_of_le_one_left hs.le hx.2).trans hs1
  have hwq := sub_le_self (1-q) hw.le
  have hmem : F x ∈ BlockSet m (1-q) ρ A δ e T := by
    refine ⟨hf x hx,?_,?_⟩
    · have hgap' : (x*s)^2/2 + (q*w+w^2/2) ≤ δ :=
        hgap.trans (hss.le.trans (min_le_left _ _))
      have hloss : 0 ≤ (x*s)^2/2 + (q*w+w^2/2) := by positivity
      have hxg := (mul_le_of_le_one_left hloss hr').trans hgap'
      unfold F
      rw [sum_gap,gap_start hx0 hx1 (hxm x hx),gap_right hw0 hwq ht hmw]
      constructor <;> linarith only [hxg,mul_nonneg hr hloss]
    · rw [blocks_energy hA hB.le (hv x hx) le_rfl hx0 hx1 hw0 hwq ht ρ (-ρ),
        hroot,neg_mul,add_neg_cancel,abs_zero]
      exact mul_nonneg hA.le he
  refine ⟨x*s,1-q-w,hx0,(mul_le_of_le_one_left hs.le hx.2).trans hs',hmw,?_,hmem⟩
  rw [mul_pow,← hss]
  exact mul_le_mul_of_nonneg_right
    (hK.trans (pow_le_pow_left₀ (by positivity) hsize 2)) (sq_nonneg _)

theorem BlockModel.endpoint_window {k : ℝ} (H : BlockModel m (1-q) ρ A B T)
    (hA : 0 < A) (hB : 0 < B) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1/2) (hm : η ≤ m) (hm' : m ≤ 1-η)
    (hq : 0 ≤ q) (hd : 0 < min δ (1-q-m)) (hd' : δ ≤ η^2/4) (he : 0 ≤ e)
    (hk : 0 < k) (hk' : k ≤ 1/2) (hkη : k ≤ η/2) (hkA : B*k ≤ A/16)
    (hK : K ≤ (k*Real.sqrt (A/B*η))^2) :
    Window (BlockSet m (1-q) ρ A δ e T) ρ (K*min δ (1-q-m)) := by
  obtain ⟨u,v,hu,hu',hv,hlen,hmem⟩ :=
    H.endpoint_blocks hA hB hr hr' hη hη' hm hm' hq hd hd' he hk hk' hkη hkA hK
  exact makeWindow hmem le_rfl hu (by linarith) (Or.inl (by linarith)) (by rwa [sub_zero])

/-- Match variance by bracketing the width to the left of the switch.
The positive interval has a prescribed width even before finding the root. -/
theorem BlockModel.switch_window {N w : ℝ} (H : BlockModel m (1-q) ρ A B T)
    (hA : 0 < A) (hB : 0 < B) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (hη' : η ≤ 1/2) (hm : m ≤ 1-η) (hq : 0 < q) (hs : q < η/2)
    (hd : 0 < δ) (he : 0 ≤ e)
    (hN : 1 ≤ N) (hmax : 2*B ≤ A*N) (hw : 0 < w) (hNw : N*w ≤ 1/2)
    (hsmall : 4*B*N*(1+N)*w^2 ≤ A) (hK : K ≤ w^2) :
    Window (BlockSet m (1-q) ρ A δ e T) ρ (K*min (q^2) (δ/q)) := by
  obtain ⟨r,hl,hlq,hNl,hfit,hmr,hcost,hlen⟩ :=
    switch_lengths hB hη' hm hq hs hd hN hw hNw hsmall
  have hfit' : 0 ≤ 1-q-N*r := by linarith
  have hq' : 0 ≤ 1-q := by linarith
  have ht : 1-q ≤ 1 := sub_le_self _ hq.le
  have htr : 1-q ≤ 1-q+r := le_add_of_nonneg_right hl.le
  have htop : 1-q+r ≤ 1 := by linarith
  let F := fun x : ℝ => blocks (1-q) (1-q+r) (1-q-x*r) (1-q) ρ (-ρ)
  have hxm (x : ℝ) (hx : x ∈ Icc (0:ℝ) N) : m ≤ 1-q-x*r :=
    hmr.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hx.2 hl.le) _)
  have hf (x : ℝ) (hx : x ∈ Icc (0:ℝ) N) : AdmissibleBlock m (1-q) ρ (F x) :=
    blockPair hr (Or.inr le_rfl) (Or.inr le_rfl) (Or.inr ⟨hxm x hx,le_rfl,rfl⟩)
  have hv (x : ℝ) (hx : x ∈ Icc (0:ℝ) N) := H.band (F x) (hf x hx)
  have hc := switch_continuous (fun x => T (F x)) hA hB hl hlq.le hN hfit' hv
    (mul_nonneg hr hl.le) (switch_lip H hl hq.le hfit' hr)
  obtain ⟨x,hx,hroot,hgap⟩ := switch_root (fun x => T (F x))
    hA hB hl hlq hN hNl hfit hmax hcost hv hc
  have hx0 := hfit'.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hx.2 hl.le) _)
  have hxt := sub_le_self (1-q) (mul_nonneg hx.1 hl.le)
  have hmem : F x ∈ BlockSet m (1-q) ρ A δ e T := by
    refine ⟨hf x hx,?_,?_⟩
    · have hxg := (mul_le_of_le_one_left hgap.1 hr').trans hgap.2
      unfold F
      rw [sum_gap,gap_right hq' htr htop ((hxm x hx).trans hxt),
        gap_right hx0 hxt ht (hxm x hx)]
      constructor <;> linarith only [hxg,mul_nonneg hr hgap.1]
    · rw [blocks_energy hA hB.le (hv x hx) hq' htr htop hx0 hxt ht ρ (-ρ),
        hroot,neg_mul,add_neg_cancel,abs_zero]
      exact mul_nonneg hA.le he
  refine makeWindow hmem hq' htr htop (Or.inr le_rfl) ?_
  rw [add_sub_cancel_left,hlen]
  exact mul_le_mul_of_nonneg_right hK (by positivity)


/-- All four constructions with one constant depending only on η and a
positive lower bound for A/B. The model and ρ may vary with the budgets. -/
theorem block_lower_uniform {r : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m τ δ e ρ A B : ℝ} {T : (ℝ → ℝ) → ℝ → ℝ},
      0 < ρ → ρ ≤ 1 → 0 < A → 0 < B → r*B ≤ A →
      η ≤ m → m ≤ 1-η → m ≤ τ → τ ≤ 1 →
      0 ≤ δ → δ ≤ η^2/4 → 0 ≤ e → e ≤ η^2/4 →
      BlockModel m τ ρ A B T →
      Window (BlockSet m τ ρ A δ e T) ρ (C * scaleSq m τ δ e) := by
  obtain ⟨k,N,w,hk,hk',hkη,hkA,hN,hmax,hw,hNw,hsmall⟩ :=
    Roots.constants η hη hr (by norm_num : (0:ℝ) < 1)
  let D := min k (min (w^2) ((k*Real.sqrt (r*η))^2))
  have hD : 0 < D := by unfold D; positivity
  have hDk : D ≤ k := min_le_left _ _
  have hDw : D ≤ w^2 := (min_le_right _ _).trans (min_le_left _ _)
  have hDb : D ≤ (k*Real.sqrt (r*η))^2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨D*(η/4), by positivity, ?_⟩
  intro m τ δ e ρ A B T hρ hρ' hA hB hratio hm hm' hmt ht hd hd' he he' H
  have hD' : D ≤ 1 := hDk.trans (by linarith)
  have hkB : B*k ≤ A/16 := by
    linarith only [hratio,mul_le_mul_of_nonneg_right hkA hB.le]
  have hDsm : 2*B*D ≤ A := by
    linarith only [hkB,hA,mul_le_mul_of_nonneg_left hDk hB.le]
  have hmax' : 2*B ≤ A*N := by
    linarith only [mul_le_mul_of_nonneg_right hmax hB.le,
      mul_le_mul_of_nonneg_right hratio (zero_le_one.trans hN)]
  have hsmall' : 4*B*N*(1+N)*w^2 ≤ A := by
    linarith only [hratio,mul_le_mul_of_nonneg_right hsmall hB.le]
  have hDb' : D ≤ (k*Real.sqrt (A/B*η))^2 :=
    hDb.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        ((le_div_iff₀ hB).mpr hratio) hη.le)) hk.le) 2)
  have hzero : (fun _ : ℝ => (0:ℝ)) ∈ BlockSet m τ ρ A δ e T := by
    refine ⟨⟨integrable_const _,Filter.Eventually.of_forall ?_⟩,?_,?_⟩
    · intro t
      exact ⟨by rw [abs_zero]; exact hρ.le,fun _ => le_rfl,fun _ _ => le_rfl⟩
    · simp [hd]
    · simpa using mul_nonneg hA.le he
  have hδ : δ ≤ η/2 := by nlinarith
  have hτ : 1-(1-τ) = τ := by ring
  have H' : BlockModel m (1-(1-τ)) ρ A B T := by rwa [hτ]
  rw [mul_assoc]
  refine lower_window hη (by linarith) hm' ht hd hδ he hD.le hzero ?_ ?_ ?_ ?_
  · intro hd0
    have hd1 : 0 < min δ (1-(1-τ)-m) := by rwa [hτ]
    simpa only [hτ] using H'.endpoint_window hA hB hρ.le hρ' hη hη' hm hm'
      (sub_nonneg.mpr ht) hd1 hd' he hk hk' hkη hkB hDb'
  · intro hq hn hp _
    simpa only [hτ] using H'.switch_window hA hB hρ.le hρ' hη' hm' hq hn hp he
      hN hmax' hw hNw hsmall' hDw
  · intro hq hp
    have hmt' : m ≤ 1-(1-τ) := by rwa [hτ]
    simpa only [hτ] using H'.far_window hA hB hρ.le hρ' hη hη' hm hmt'
      hd hp he' hq hD hD' hDsm
  · intro hq hn hp
    simpa only [hτ] using H'.near_window hA hB hρ.le hρ' (hη.le.trans hm) hm'
      hd hp hq hn hD hD' hDsm

/-- Specialization to fixed positive slope bounds. -/
theorem block_lower {η ρ A B : ℝ} (hη : 0 < η) (hη' : η ≤ 1/2)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m τ δ e : ℝ} {T : (ℝ → ℝ) → ℝ → ℝ},
      η ≤ m → m ≤ 1-η → m ≤ τ → τ ≤ 1 →
      0 ≤ δ → δ ≤ η^2/4 → 0 ≤ e → e ≤ η^2/4 →
      BlockModel m τ ρ A B T →
      Window (BlockSet m τ ρ A δ e T) ρ (C * scaleSq m τ δ e) := by
  obtain ⟨C,hC,h⟩ := block_lower_uniform hη hη' (div_pos hA hB)
  refine ⟨C,hC,?_⟩
  intro m τ δ e T
  exact h hρ hρ' hA hB (div_mul_cancel₀ A hB.ne').le

end Canc
