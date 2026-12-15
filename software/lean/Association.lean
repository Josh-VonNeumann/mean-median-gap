import ClipReal

/-!
# Association and a quantitative lower bound

Two increasing functions on the rank interval have nonnegative covariance.
If one function is centered, we obtain a lower bound in terms of its absolute
first moment and the other function's absolute deviation from a suitable level.
-/

noncomputable section
open MeasureTheory Filter Set Gram

namespace Sharp

/-- A function with a nondecreasing representative on the open rank interval. -/
def Inc (u : ℝ → ℝ) : Prop :=
  ∃ q : ℝ → ℝ, MonotoneOn q (Ioo 0 1) ∧ u =ᵐ[μ] q

private theorem mean_const (c : ℝ) : (∫ _x, c ∂μ) = c := by
  rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Ioc]
  simp

/-- Chebyshev's association inequality, obtained by integrating the two-point
inequality first in one variable and then in the other. -/
theorem assoc {Y U : ℝ → ℝ} (my : Inc Y) (mu : Inc U)
    (iy : Integrable Y μ) (iu : Integrable U μ) (iyu : Integrable (fun x => Y x * U x) μ) :
    (∫ x, Y x ∂μ) * (∫ x, U x ∂μ) ≤ ∫ x, Y x * U x ∂μ := by
  obtain ⟨p, hp, ep⟩ := my
  obtain ⟨q, hq, eq⟩ := mu
  have h : ∀ᵐ x ∂μ, Y x * (∫ t, U t ∂μ) + (∫ t, Y t ∂μ) * U x ≤
      Y x * U x + ∫ t, Y t * U t ∂μ := by
    filter_upwards [ae_interior, ep, eq] with x hx ex fx
    have hxy : ∀ᵐ t ∂μ, Y x * U t + Y t * U x ≤ Y x * U x + Y t * U t := by
      filter_upwards [ae_interior, ep, eq] with t ht et ft
      rw [ex, fx, et, ft]
      rcases le_total x t with h | h
      · linarith only [mul_nonneg (sub_nonneg.mpr (hp hx ht h)) (sub_nonneg.mpr (hq hx ht h))]
      · linarith only [mul_nonneg (sub_nonneg.mpr (hp ht hx h)) (sub_nonneg.mpr (hq ht hx h))]
    have hi := integral_mono_ae ((iu.const_mul (Y x)).add (iy.mul_const (U x)))
      ((integrable_const (Y x * U x)).add iyu) hxy
    simp only [Pi.add_apply] at hi
    rw [integral_add (iu.const_mul (Y x)) (iy.mul_const (U x)),
      integral_add (integrable_const (Y x * U x)) iyu, integral_const_mul,
      integral_mul_const, mean_const] at hi
    exact hi
  have hi := integral_mono_ae ((iy.mul_const _).add (iu.const_mul _))
    (iyu.add (integrable_const _)) h
  simp only [Pi.add_apply] at hi
  rw [integral_add (iy.mul_const _) (iu.const_mul _),
    integral_add iyu (integrable_const _), integral_const_mul, integral_mul_const,
    mean_const] at hi
  linarith only [hi]

/-- If the centered function is nonzero in L¹, its strict signs lie on
opposite sides of some value of the other increasing function. -/
private theorem separating_level {Y U : ℝ → ℝ} (my : Inc Y) (mu : Inc U)
    (hu : (∫ x, U x ∂μ) = 0) (hn : (∫ x, |U x| ∂μ) ≠ 0) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, (U x < 0 → Y x ≤ c) ∧ (0 < U x → c ≤ Y x) := by
  obtain ⟨p, hp, ep⟩ := my
  obtain ⟨q, hq, eq⟩ := mu
  have hneg : ∃ x ∈ Ioo (0 : ℝ) 1, q x < 0 := by
    by_contra h
    apply hn
    refine Eq.trans (integral_congr_ae ?_) hu
    filter_upwards [ae_interior, eq] with x hx ex
    rw [ex]
    exact abs_of_nonneg (not_lt.mp (fun h' => h ⟨x, hx, h'⟩))
  have hpos : ∃ x ∈ Ioo (0 : ℝ) 1, 0 < q x := by
    by_contra h
    apply hn
    calc
      _ = ∫ x, -U x ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_interior, eq] with x hx ex
        rw [ex]
        exact abs_of_nonpos (not_lt.mp (fun h' => h ⟨x, hx, h'⟩))
      _ = 0 := by rw [integral_neg, hu, neg_zero]
  let S := {t | ∃ x ∈ Ioo (0 : ℝ) 1, q x < 0 ∧ t = p x}
  obtain ⟨a, ha, h₁⟩ := hneg
  obtain ⟨b, hb, h₂⟩ := hpos
  have hne : S.Nonempty := ⟨p a, a, ha, h₁, rfl⟩
  have bound : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < q x → p x ∈ upperBounds S := by
    rintro x hx hx' _ ⟨y, hy, hy', rfl⟩
    apply hp hy hx
    exact le_of_not_ge fun h => (not_le.mpr (hy'.trans hx')) (hq hx hy h)
  refine ⟨sSup S, ?_⟩
  filter_upwards [ae_interior, ep, eq] with x hx ex fx
  rw [ex, fx]
  exact ⟨fun h => le_csSup ⟨p b, bound b hb h₂⟩ ⟨x, hx, h, rfl⟩,
    fun h => csSup_le hne (bound x hx h)⟩

private theorem map_inc {Y : ℝ → ℝ} (my : Inc Y) (f : ℝ → ℝ) (hf : Monotone f) :
    Inc (fun x => f (Y x)) := by
  obtain ⟨p, hp, ep⟩ := my
  refine ⟨fun x => f (p x), fun _ hx _ ht h => hf (hp hx ht h), ?_⟩
  exact ep.mono fun _ hx => congrArg f hx

private theorem part_product {Y U : ℝ → ℝ} (iyu : Integrable (fun x => Y x * U x) μ)
    (f : ℝ → ℝ) (hf : ∀ t, |f t| ≤ |t|)
    (iy : Integrable (fun x => f (Y x)) μ) (iu : Integrable (fun x => f (U x)) μ) :
    Integrable (fun x => f (Y x) * f (U x)) μ := by
  refine iyu.abs.mono' (iy.aestronglyMeasurable.mul iu.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (hf _) (hf _) (abs_nonneg _) (abs_nonneg _)

private theorem min_integrable {Y : ℝ → ℝ} (iy : Integrable Y μ) :
    Integrable (fun x => min (Y x) 0) μ :=
  iy.inf (integrable_const 0)

private theorem mean_abs {Y : ℝ → ℝ} (iy : Integrable Y μ) :
    (∫ x, |Y x| ∂μ) = (∫ x, max (Y x) 0 ∂μ) - ∫ x, min (Y x) 0 ∂μ := by
  rw [← integral_sub iy.pos_part (min_integrable iy)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [max_sub_min_eq_abs, zero_sub, abs_neg]

private theorem mean_parts {U : ℝ → ℝ} (iu : Integrable U μ) (hu : (∫ x, U x ∂μ) = 0) :
    (∫ x, max (U x) 0 ∂μ) = (∫ x, |U x| ∂μ) / 2 ∧
    (∫ x, min (U x) 0 ∂μ) = -((∫ x, |U x| ∂μ) / 2) := by
  have h : (∫ x, max (U x) 0 ∂μ) + (∫ x, min (U x) 0 ∂μ) = 0 := by
    rw [← integral_add iu.pos_part (min_integrable iu)]
    simp only [max_add_min, add_zero, hu]
  rw [mean_abs iu]
  constructor <;> linarith only [h]

/-- With signs aligned, the product splits into two products of increasing
functions. Centering gives their respective factors opposite means. -/
private theorem aligned {Y U : ℝ → ℝ} (my : Inc Y) (mu : Inc U)
    (iy : Integrable Y μ) (iu : Integrable U μ) (iyu : Integrable (fun x => Y x * U x) μ)
    (hu : (∫ x, U x ∂μ) = 0)
    (hs : ∀ᵐ x ∂μ, (U x < 0 → Y x ≤ 0) ∧ (0 < U x → 0 ≤ Y x)) :
    (∫ x, |U x| ∂μ) / 2 * (∫ x, |Y x| ∂μ) ≤ ∫ x, Y x * U x ∂μ := by
  have ip := part_product iyu (fun t => max t 0)
    (fun t => by simpa using abs_max_sub_max_le_abs t 0 0) iy.pos_part iu.pos_part
  have im := part_product iyu (fun t => min t 0)
    (fun t => by
      change |min t 0| ≤ |t|
      rcases le_total t 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, abs_zero]
        exact abs_nonneg t) (min_integrable iy) (min_integrable iu)
  have mp : Monotone (fun t : ℝ => max t 0) := fun _ _ h => max_le_max_right _ h
  have mm : Monotone (fun t : ℝ => min t 0) := fun _ _ h => min_le_min_right _ h
  have hp := assoc (map_inc my _ mp) (map_inc mu _ mp) iy.pos_part iu.pos_part ip
  have hm := assoc (map_inc my _ mm) (map_inc mu _ mm) (min_integrable iy) (min_integrable iu) im
  obtain ⟨ep, em⟩ := mean_parts iu hu
  rw [ep] at hp
  rw [em] at hm
  have he : (∫ x, Y x * U x ∂μ) = (∫ x, max (Y x) 0 * max (U x) 0 ∂μ) +
      ∫ x, min (Y x) 0 * min (U x) 0 ∂μ := by
    rw [← integral_add ip im]
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rcases lt_trichotomy (U x) 0 with h | h | h
    · simp only [max_eq_right h.le, min_eq_left h.le, min_eq_left (hx.1 h), mul_zero, zero_add]
    · simp [h]
    · simp only [max_eq_left h.le, min_eq_right h.le, max_eq_left (hx.2 h), mul_zero, add_zero]
  rw [he, mean_abs iy]
  linarith only [hp, hm]

/-- A quantitative lower bound for covariance with a centered increasing
function. The level may be chosen at a jump or in a flat interval. -/
theorem cov_lower {Y U : ℝ → ℝ} (my : Inc Y) (mu : Inc U)
    (iy : Integrable Y μ) (iu : Integrable U μ) (iyu : Integrable (fun x => Y x * U x) μ)
    (hu : (∫ x, U x ∂μ) = 0) :
    ∃ c : ℝ, (∫ x, |U x| ∂μ) / 2 * (∫ x, |Y x - c| ∂μ) ≤ ∫ x, Y x * U x ∂μ := by
  by_cases hz : (∫ x, |U x| ∂μ) = 0
  · refine ⟨0, ?_⟩
    rw [hz, zero_div, zero_mul]
    simpa only [hu, mul_zero] using assoc my mu iy iu iyu
  obtain ⟨c, hc⟩ := separating_level my mu hu hz
  have im : Integrable (fun x => Y x - c) μ := iy.sub (integrable_const c)
  have ip : Integrable (fun x => (Y x - c) * U x) μ := by
    simp_rw [sub_mul]
    exact iyu.sub (iu.const_mul c)
  have he : (∫ x, (Y x - c) * U x ∂μ) = ∫ x, Y x * U x ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub iyu (iu.const_mul c), integral_const_mul, hu, mul_zero, sub_zero]
  refine ⟨c, ?_⟩
  rw [← he]
  apply aligned (map_inc my (fun t => t - c) (fun _ _ h => sub_le_sub_right h c))
    mu im iu ip hu
  filter_upwards [hc] with x hx
  exact ⟨fun h => sub_nonpos.mpr (hx.1 h), fun h => sub_nonneg.mpr (hx.2 h)⟩

end Sharp
