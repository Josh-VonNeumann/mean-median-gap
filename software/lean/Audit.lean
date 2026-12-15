import Stability
import Lean.Util.CollectAxioms

/-!
# Project-wide axiom audit

Visit all safe declarations in every imported project module, including private
and generated lemmas. Use one shared traversal of the dependency graph.
Print the individual axiom lists for the main results as well.
-/
open Lean

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut mods := 0
  let included : Array Name := #[`AllOrders, `Anchor, `AnchorSq, `Association, `AtomicTail, `BandModel, `BandOrders, `BlockLip, `BlockModel, `CancBranch, `CancCeiling, `CancDivide, `CancDual, `CancEndpoint, `CancFubini, `CancIntegral, `CancMass, `CancPotential, `CancProject, `CancRange, `CancRates, `CancUpper, `CancVariance, `CancWeight, `Cancellation, `Cap, `ClipReal, `Clipped, `ClippedPower, `CommonMoment, `Cutoff, `Endpoints, `EnvelopePower, `GapBudget, `Gram, `Insurance, `LawGap, `LawOrders, `Localization, `LowerScale, `MaxCost, `Mixed, `MongeRank, `MongeValues, `Monotone, `Optimal, `Optimizer, `Pair, `PairMoment, `PowerCost, `Prescribed, `RankCone, `RankDual, `Roots, `SharpBand, `Sparse, `Stability, `StrictClip, `Switch, `TailCriterion, `TailFloor, `TailRates, `Tangent, `Transport, `TwoAtom, `Variation, `Weighted, `WindowBlocks]
  for i in [:env.header.moduleNames.size] do
    if included.contains env.header.moduleNames[i]! then
      mods := mods + 1
      for c in env.header.moduleData[i]!.constants do
        if let .axiomInfo _ := c then
          throwError "Local axiom {c.name}"
        if !c.isUnsafe then
          names := names.push c.name
  unless mods == included.size && names.size > 0 do
    throwError "No declarations found"
  let visit : CollectAxioms.M Unit := do
    for n in names do
      CollectAxioms.collect n
  let (_, state) := (visit.run env).run {}
  for ax in state.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Checked {names.size} safe declarations across {mods} project modules, including generated declarations."
  logInfo m!"Axioms used by their transitive dependencies {state.axioms}"

#print axioms Gram.prescribed_positive
#print axioms Gram.prescribed_at_cutoff
#print axioms Gram.prescribed_zero
#print axioms Gram.attained_at_cutoff
#print axioms Gram.attained_zero
#print axioms RankCone.exact_comparison
#print axioms Sharp.phi_covariance
#print axioms Sharp.quantitative_moment
#print axioms Sharp.envelope_finite
#print axioms Sharp.envelope_two
#print axioms Sharp.envelope_infty
#print axioms Sharp.best_finite
#print axioms Sharp.best_two
#print axioms Sharp.best_infty
#print axioms Sparse.jump_norm_summable
#print axioms Sparse.common_variance
#print axioms Sparse.fixed_variance_sharpness
#print axioms Switch.moving_switch
#print axioms Switch.fixed_peak
#print axioms Canc.changeQ_mean_zero
#print axioms Canc.variance_identity
#print axioms Canc.adj_lower
#print axioms Canc.pot_lip
#print axioms Canc.changeQ_dual
#print axioms Canc.mass_bound16
#print axioms Canc.project_test
#print axioms Canc.cancellation
#print axioms Canc.energy_cancel
#print axioms Canc.weighted_error
#print axioms Canc.switch_bound
#print axioms Canc.joint_upper
#print axioms Canc.joint_rates
#print axioms Canc.ceiling_loss
#print axioms Canc.peak_loss
#print axioms Canc.ceiling_rates

#print axioms Canc.Band.best_exists
#print axioms Canc.Band.feasible_energy
#print axioms Canc.Band.ceiling_exists
#print axioms Canc.Band.lower_distance
#print axioms Canc.Band.upper_distance
#print axioms Canc.Band.lower_of_window
#print axioms Canc.Band.upper_of_window
#print axioms Canc.Band.sharp_band
#print axioms Canc.Band.sharp_orders
#print axioms Canc.Band.sharp_ceiling_orders
#print axioms Canc.Band.trial_sup
#print axioms Canc.Band.fixed_trial
#print axioms Canc.Band.peak_trial
#print axioms Canc.Band.sharp_uniform
#print axioms Canc.Band.worst_necessary
#print axioms Canc.Band.worst_sufficient
#print axioms Canc.Band.anchor_upper
#print axioms Canc.Band.anchor_lower
#print axioms Canc.fixed_interior
#print axioms Canc.fixed_peak_scale
#print axioms Canc.uniform_scale
#print axioms Canc.sup_scale
#print axioms Canc.uniform_second
#print axioms Canc.window_necessary
#print axioms Canc.window_sufficient
#print axioms Canc.variance_window
#print axioms Canc.variance_window_converse
#print axioms Canc.lower_alternative
#print axioms Canc.Window.moments
#print axioms Canc.Window.all_orders
#print axioms Canc.block_lower_uniform
#print axioms Canc.joint_orders
#print axioms Canc.ceiling_orders
#print axioms Canc.tail_left
#print axioms Canc.tail_right
#print axioms Canc.tail_weighted_error
#print axioms Canc.moment_cancellation
#print axioms Canc.tail_switch_bound
#print axioms Canc.tail_joint_rates
#print axioms Canc.effective_moment
#print axioms Canc.upper_tail_floor
#print axioms Canc.effective_rates
#print axioms RankOT.dual_ranks
#print axioms RankOT.minimum_cost
#print axioms RankOT.law_probability
#print axioms RankOT.law_centered
#print axioms RankOT.law_second
#print axioms RankOT.transport_identity
#print axioms RankOT.fourth_identity
#print axioms RankOT.quantile_map
#print axioms RankOT.gap_identity
#print axioms RankOT.best_iff
#print axioms RankOT.unique_law
#print axioms RankOT.trials_eq
#print axioms RankOT.all_trials_eq
#print axioms RankOT.uniform_law
#print axioms RankOT.sharp_law
#print axioms RankOT.monge_rank
#print axioms RankOT.power_monge
#print axioms RankOT.minimum_monge
#print axioms RankOT.minimum_power
#print axioms RankOT.max_displacement
#print axioms RankOT.max_coupling_iff
#print axioms RankOT.max_transport_identity
#print axioms RankOT.max_attainment
#print axioms RankOT.max_lower
#print axioms RankOT.max_upper
#print axioms RankOT.power_identity
#print axioms RankOT.upper_law
#print axioms RankOT.lower_law
#print axioms RankOT.sharp_all_laws
#print axioms RankOT.sharp_ceiling_laws
#print axioms Roots.endpoint_root
#print axioms Roots.switch_root
#print axioms Roots.endpoint_continuous
#print axioms Roots.switch_continuous
#print axioms Roots.far_budget
#print axioms Roots.near_budget
#print axioms Insurance.charged
#print axioms Insurance.gamma_mono
#print axioms Insurance.residual_nonneg
#print axioms Insurance.certificate
#print axioms Insurance.minimum_ceiling
#print axioms Insurance.arc_certificate
#print axioms AtomicTail.first_cut
#print axioms AtomicTail.third_cut
#print axioms AtomicTail.median_atom_ae
#print axioms AtomicTail.median_atom
#print axioms AtomicTail.no_atom
#print axioms Canc.anchored_second
#print axioms Canc.Band.anchor_sq_upper
