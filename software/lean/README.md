# Verification guide for the Lean project

This is a partial formalization of *Sharp stability and loss of uniformity for the mean–median gap*. The main joint estimate in the normalized positive slope band is proved for every Wasserstein order, including infinity. Supplement S5 describes the scope, the treatment of the quadratic case and the parts of the article that still rely on written proofs.

## Check the statements first

Open [THEOREMS.txt](THEOREMS.txt) and search for the declaration names below. The file includes their types and selected definitions, in particular the quantifiers in the bounds. The two declarations in the first row give upper bounds for every admissible competitor and one lower witness for all orders. The quadratic results in the second row also bound actual suprema of fourth powers.

| Result | Declarations | Scope |
|---|---|---|
| Theorem 3.1 and the centered part of Corollary 3.1 | `RankOT.sharp_all_laws`, `RankOT.sharp_ceiling_laws` | All real orders from one through infinity. The centered reference maximizes the gap at the target level or under the ceiling. At prescribed variance the upper estimate allows negative shortfall and the lower witness has nonnegative shortfall. |
| Worst levels and fixed levels | `RankOT.sharp_law`, `RankOT.uniform_law`, `RankOT.trials_eq`, `Canc.Band.fixed_trial`, `Canc.Band.peak_trial` | Finite bounds at a target variance and across all levels. Necessary and sufficient conditions for a distance of order the square root of the combined budget. |
| Optimization in the positive band | `Canc.Band.best_exists`, `Canc.Band.ceiling_exists`, `RankOT.unique_law` | Feasible levels, both arcs, optimality and uniqueness. The laws are centered and slopes are identified up to null sets. |
| General increments in Proposition 2.1 | `AtomicTail.first_cut`, `third_cut`, `median_atom_ae`, `no_atom` | Signed comparisons for arbitrary dominating measures with the stated integrability and signs, including partial cuts and atoms. |
| Law and transport | `RankOT.quantile_map`, `gap_identity`, `minimum_cost`, `minimum_monge`, `minimum_power`, `max_attainment` | Generalized inverse of the distribution function, common-rank optimality over Borel couplings and the least displacement bound. The transport argument allows flat ranks. |
| Lemma 3.1 and the upper bound | `Canc.variance_identity`, `project_test`, `cancellation`, `joint_rates` | Projection of the dual test, uniform at a moving switch including the endpoint. |
| Four lower constructions | `Roots.endpoint_root`, `Roots.switch_root`, `Roots.far_budget`, `Roots.near_budget`, `Canc.block_lower_uniform`, `Canc.Band.sharp_band` | Variance roots for the actual varying potentials, equal-gap alternatives, feasibility, and sharp slope and centered moment bounds. |
| Anchoring under a ceiling | `Canc.Band.anchor_upper`, `anchor_lower`, `anchor_sq_upper`, `Canc.anchored_second` | Error at the split and anchored second moment. |
| Section 4 | `Switch.moving_switch`, `Switch.fixed_peak` | Example families with parameter intervals and exact formulas. |
| Section 5 | `Canc.tail_weighted_error`, `effective_moment`, `upper_tail_floor`, `effective_rates` | Reduced weight and conditional upper estimates for the slope mass, centered first moment and centered second moment. |
| Section 6 | `Insurance.charged`, `gamma_mono`, `certificate`, `arc_certificate`, `minimum_ceiling` | Reflected slope identities, augmented quadratic bound given the support and feasibility hypotheses, and rigidity at zero excess. |
| Section 7 | `Gram.prescribed_positive`, `prescribed_zero`, `attained_at_cutoff`, `attained_zero` | Feasibility and supremum in (7.1) for centered monotone representatives and attainment tests for strict benchmarks. |
| Section 8 and Appendix B | `Sharp.envelope_finite`, `envelope_two`, `envelope_infty`, `best_finite`, `best_two`, `best_infty`, `Sparse.fixed_variance_sharpness` | Common-envelope bounds, sharp coefficients, (B.1) and the kernel construction in Theorem B.1. |

## Conventions

Use Lebesgue measure on (0,1]. Divide the slope functions and the two bounds A and B by the maximum allowed width h. The width in Lean is between ρ = h₀/h and one. Use a positive ratio floor R ≤ A/B. A rank m must lie in [η, 1−η]. The parameter r in the namespace `Canc.Band` denotes the oriented rank m₀. The normalized signed gap shortfall has budget δ. The absolute energy error has budget (A/h)e in the original notation. `Canc.scaleSq` denotes L² and omits the quotient at the peak.

In `RankOT`, the set `family` contains laws of centered primitives of admissible slopes. The gap uses their actual mean and lower quantile. The cost `W2sq` is the infimum of the expected squared displacement. Its square is the fourth power of the distance. `Wp` takes the p-th root of the minimum power cost. `Winfty` uses displacement budgets. Bounds on the trial sets are finite inequalities. The article takes roots, restores units and interprets the rates. The constants in a formal estimate can differ from those in print.

The comparison problem uses the real space L² on the rank interval. `Gram.Increasing` requires an almost-everywhere monotone representative, and `Gram.Centered` fixes its mean. The approximating sequence in the formal proof uses one-sided centered steps. The paper uses symmetric steps.

## Limits

The general increment-measure path and its uniqueness outside the bounded positive band remain in the written proof. Other written steps include general anchored orders, the necessity and lower results for vanishing lower slopes, the passage from contracts to reflected slopes, multiplier selection and the full sharp insurance rates. The coefficient in (7.2), Corollary A.1, (B.3), Proposition B.1 and Supplements S1–S4 are outside the formal claims. The audit checks the encoded statements. Mathematical review is needed to compare their assumptions with the manuscript.

## Reproduction

Use Git, [elan](https://github.com/leanprover/elan) and a POSIX shell. From this folder run

```sh
sh verify.sh
```

The script downloads missing dependencies and the Mathlib cache, builds Stability, then runs two inspection drivers. The Lake files are at the top of the repository, where Lake and the package index Reservoir look for them. To inspect the outputs separately after the build, run from the top of the repository

```sh
lake env lean -DwarningAsError=true software/lean/Audit.lean
lake env lean -DwarningAsError=true software/lean/Statements.lean
```

The recorded Linux validation used Lean 4.19.0, Mathlib v4.19.0 and the locked dependency revisions. A temporary local manifest and the Mathlib binary cache supplied dependencies. Each project module was built from source in dependency order using `lean -DwarningAsError=true -o` with a fresh project output directory. No project proof objects are distributed. The release uses the original pinned Git manifest. On 16 December 2026 `verify.sh` also passed on Windows with newly cloned dependencies, and its two listings matched AUDIT.txt and THEOREMS.txt.

## Use it in another project

The project must use Lean 4.19.0 and Mathlib v4.19.0. Add this to its `lakefile.toml`:

```toml
[[require]]
name = "gapStability"
git = "https://github.com/Josh-VonNeumann/mean-median-gap.git"
rev = "main"
```

Then `import LawOrders` gives the main theorem, and `import MongeValues` gives optimality of the common-rank coupling for every order p ≥ 1. The modules have short names such as `Pair` and `Switch`, which can clash with modules of the same name in your project.

[The audit](AUDIT.txt) covers 972 safe declarations in 68 modules, including generated declarations. The audit rejects project axioms and checks every transitive axiom dependency against propext, Quot.sound and Classical.choice. It also reports 126 individual results. The order of the axiom names may vary. `Statements.lean` and `Audit.lean` are inspection drivers outside the module count. Neither the declaration count nor the selected result count measures the fraction of the paper verified.

Large language models wrote the proofs and this guide, mainly OpenAI ChatGPT. Lean checks the proofs. Whether the formal statements say what the paper says needs human review, and no independent expert has done it.
