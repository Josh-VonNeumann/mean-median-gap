import Insurance

/-!
# A continuous optimal-transport dual pair on ranks

For two nonnegative integrable slopes the primitive of the product of
the first slope and the second centered quantile provides the first
potential. The complementary potential is chosen to give equality on
the diagonal. Flat intervals in either quantile are allowed.
-/

noncomputable section
open MeasureTheory Set Gram Filter Canc Insurance

namespace RankOT

theorem monotone_changeQ {g : ℝ → ℝ} (hg : Integrable g μ)
    (hp : ∀ᵐ t ∂μ, 0 ≤ g t) : Monotone (changeQ g) := by
  intro u v huv
  apply sub_nonneg.mp
  rw [increment hg huv]
  exact integral_nonneg_of_ae (ae_restrict_of_ae hp)

/-- Dual functions for the product objective, with equality on equal ranks. -/
theorem dual_ranks {g h : ℝ → ℝ} (hg : Integrable g μ) (hh : Integrable h μ)
    (hp : ∀ᵐ t ∂μ, 0 ≤ g t) (hp' : ∀ᵐ t ∂μ, 0 ≤ h t) :
    ∃ F G : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧ ContinuousOn G (Icc 0 1) ∧
      (∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, changeQ g u * changeQ h v ≤ F u + G v) ∧
      (∀ u ∈ Icc (0:ℝ) 1, changeQ g u * changeQ h u = F u + G u) := by
  let f := fun t => changeQ h t * g t
  let F := fun u => ∫ t in Ioc 0 u, f t ∂μ
  let G := fun u => changeQ g u * changeQ h u - F u
  have hi : Integrable f μ := hg.bdd_mul' (integrable_changeQ hh).aestronglyMeasurable
    (Eventually.of_forall (changeQ_bound hh))
  have hc : ContinuousOn F (Icc (0:ℝ) 1) :=
    intervalIntegral.continuousOn_primitive hi.integrableOn
  have hm := monotone_changeQ hh hp'
  have diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      F y - F x = ∫ t in Ioc x y, f t ∂μ := by
    unfold F
    rw [← increment hi hx, ← increment hi (hx.trans hxy), ← increment hi hxy]
    ring
  refine ⟨F, G, hc, ((continuous_primitive hg).mul (continuous_primitive hh)).sub hc, ?_, ?_⟩
  · intro u hu v hv
    dsimp only [G]
    rcases le_total v u with hvu|huv
    · have hl : changeQ h v * (changeQ g u - changeQ g v) ≤ F u - F v := by
        rw [diff v u hv.1 hvu, increment hg hvu, ← integral_const_mul]
        refine integral_mono_ae ((hg.integrableOn (s := Ioc v u)).const_mul _) hi.integrableOn ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := v) (b := u)),
          ae_restrict_of_ae hp] with t ht hgt
        exact mul_le_mul_of_nonneg_right (hm ht.1.le) hgt
      linarith only [hl]
    · have hr : F v - F u ≤ changeQ h v * (changeQ g v - changeQ g u) := by
        rw [diff u v hu.1 huv, increment hg huv, ← integral_const_mul]
        refine integral_mono_ae hi.integrableOn ((hg.integrableOn (s := Ioc u v)).const_mul _) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := u) (b := v)),
          ae_restrict_of_ae hp] with t ht hgt
        exact mul_le_mul_of_nonneg_right (hm ht.2) hgt
      linarith only [hr]
  · intro u _
    dsimp only [G]
    ring

end RankOT
