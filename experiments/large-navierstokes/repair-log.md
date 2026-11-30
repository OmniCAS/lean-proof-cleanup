# Block "repair" log (contract `NavierStokes.ModulatedCone.Repaired.exists_with_moment_repair`)

Start: Thu Nov 26 12:17 CST 2026

Counters (updated as I go): builds 2, scratch checks 0, gates 0 (1 running).

## What the block proves and how

The contract: after the radial modulation at integer frequency N and a five-row moment repair
in a reserved patch, the repaired profiles R are in the true cone on the window and on the
following nominal patch, the five histories after the patch equal the nominal ones, and germs
outside the patch are unchanged.

Current proof (base, 3,501 lines incl. 434 dead):
- `ModulatedHistories.actual_repair_family`: for every frequency N ≥ N₀ a smooth coefficient curve
  c solving the five moment equations against the modulation debt, with first jets ≤ Cc/N
  (inverse branch from `FiveProfileMoments.exists_normalized_repair`, rescaled chain-rule jet bound
  `smooth_solver_linear_jets`).
- History differences: integrand bounds O(1/N) from the periodic-family trick
  (`RadialModulation.uniform_periodic_family_eta_jets`: phase N log X, amplitude 1/N), integrated
  over the window; repair history differences O(ε) from the edit jet bounds.
- Stocks: `ModulatedStockBounds.profile_stocks_lipschitz` (174 lines) — a Lipschitz bound of the
  two stock maps in the 12 data coordinates on a compact convex data set (mean value theorem).
- Shears: in the window, exact identity "realized shear − loop value = (1/N)·smooth periodic
  factor" (`realized_shears_uniform_bound`); after the window a C¹ perturbation estimate of the
  shear quotients (`compact_shear_perturbation`).
- Cone: three stability lemmas (compact periodic loop, nominal patch, cthickening of the image
  inside the open cone) and two layers of integer-threshold bookkeeping
  (`repaired_trueCone_of_bounds`, `profiles_trueCone`, `Repaired.profile_stocks_rate`).

## Arguments considered

A. One compactness argument for the whole cone condition (adopted). The set of
   (point, 12 data coordinates, two shears) whose stocks and shears lie in the true cone is
   open (continuity of the explicit stock formulas, `fun_prop` with the non-vanishing
   denominators as dischargers). The nominal tuples form two compact images (loop region over
   one period, nominal patch with (E, ∂E, ∂U) in place of the shears), so a single
   `IsCompact.exists_cthickening_subset_open` gives one tolerance ρ. This replaces the stock
   Lipschitz bound (mean value theorem on a convex data set), the three stability lemmas, the
   quotient perturbation estimate for the shears on the nominal patch, and two layers of
   integer-threshold bookkeeping. Reaches the fixed statement; banked as block-repair-2.
B. Order-one solver jets (adopted). The contract only uses first jets of the coefficient curve.
   `exists_normalized_repair` already supplies ‖g z‖ ≤ C‖z‖ and ‖Dg z‖ ≤ C on the ball, so the
   first jet of g∘v is bounded directly by the chain rule; the general rescaled Faà di Bruno
   estimate `smooth_solver_linear_jets` (102 lines) is deleted.
C. History restoration via the general repair identity (adopted, being built). The identity
   "repaired history − nominal = window difference + patch difference" was already proved
   inside `repaired_axisHistory_jets`; lifting it to a theorem lets `actual_histories_restored`
   be a short consequence (patch difference = physical moments by the local profile change),
   instead of a second, parallel integral computation.

## Changes

1. Deleted the seven dead declarations (434 lines). Gate PASS, tag block-repair-1 (3,060 lines).
2. Argument A: new `isOpen_stockCone`, `cone_tolerance`, `Repaired.profile_data_bound` (extracted),
   new contract proof with one frequency choice; deleted `compact_periodic_stockShear_stable`,
   `realized_loop_stable`, `exists_integer_frequency`, `nominal_stockShear_stable`,
   `repaired_trueCone_of_bounds`, `Repaired.profile_stocks_rate`, `Repaired.profiles_trueCone`,
   `stockShearCone`, `ModulatedStockBounds.profile_stocks_lipschitz`, `dataSet`.
   Gate PASS, tag block-repair-2 (2,627 lines).
3. Argument B, plus: `profileData_error_bound` and the row/`historyIndex` conversions folded into
   `profile_data_bound` (pi-norm of the row vectors); `TrueConeLoop.family_pointwise_properties`
   reduced to the cone conjunct, the only one used. Build passes (2,456 lines); gate running.

4. (Recovered from the server history by the closeout run; the rewriting run did not get to log
   it.) Argument C: history restoration through the general repair identity; compact germ lemmas.
   Tag block-repair-4 = `45ebe88`, block gate PASS in the run (G1–G4, contract, locality, the five
   modules holding users of the block), 2,313 lines.
5. (Uncommitted when the run was cut off.) `density_rate` lifted to a lemma; the three
   `*_eta_jets` lemmas (`realized_profiles_uniform_eta_jets`, `uniform_modulatedE_eta_jets`,
   `uniform_modulatedU_eta_jets`) deleted, their uses shortened in `ModulatedCone`,
   `ModulatedHistories` and `ParametricModulation`; 4 files, +106/−220 (53 lines out of
   `RadialModulation`). Its last build in the run passed (38 s), no gate.

## Given up

Nothing was recorded as given up; the run was cut off mid-way (see Closeout).

## Closeout (2026-11-27, written by the closeout run, not by the rewriting run)

- The rewriting run was cut off by the account's usage limit at about 13:08 CST on 2026-11-26
  (HTTP 429), about 51 minutes after its start. It did not stop on its own. Token count unknown.
- Before doing anything, the closeout checked that the local mirror, the last pushed copies and the
  server working copy agreed on all 11 files and saved the uncommitted change as a diff.
- The uncommitted step 5 was gated once, unchanged: block gate `closeout-post45ebe88` PASS on
  2026-11-27 (whole-project incremental build 409 s, 0 warnings; build of the 5 modules holding
  users of the block ok; contract fingerprint unchanged; all changes inside the block), block
  3,501 -> 2,199 lines. Committed as `26c346e`, tags `block-repair-5` and `block-repair-final`.
- Then merged with the other two blocks into the main copy (see the project's progress log).

## Verdict

Block 3,501 -> 2,199 lines (1.59x; the 3,501 includes 7 dead declarations, 434 lines, taken into
the block by `--free-dead-users`; against the 3,067 lines of live block, 1.39x). Stopped at the
user's request, close to where the run was cut off. This is **not** a finding that the block
cannot be compressed further: every step still removed 100–430 lines and the run had not reached
a "only polishing left" judgement.

## Continuation (2026-11-30)

Start: Mon Nov 30 10:54 CST 2026. Resume state confirmed: 2,199 lines, clean build (1 build).

6. `TrueConeLoop.family_pointwise_properties`: the two nested generalized helpers
   (`constructed_trueCone`, `seed_cone`) and four one-use lemmas about the speed cutoff were
   replaced by one straight proof at the point x (variance root bounded by sqrt(3/aMin) via
   `Real.abs_le_sqrt`). 101 → ~45 lines. Gate PASS, tag block-repair-6 (2,143 lines).
7. `realized_shears_uniform_bound`: the exact-factor route (an `axialErrorFactor` made continuous
   at inverse frequency 0 through `meanExp`, its continuity proof, the factor identities and two
   error-factor definitions) replaced by direct bounds for n ≥ N₁: four
   compact-periodic sup bounds (slow radial derivatives, primitive, axial loop) and
   `Real.abs_exp_sub_one_le` for |exp(-A/n) - 1| ≤ 2|A|/n once |A|/n ≤ 1. The statement gains
   the threshold N₁ (only the contract uses it). Build passes; gate running.
   Gate PASS (2,109 lines). Committed `1e0afe4` with the tag block-repair-final-2 (the final
   state; no separate block-repair-7 tag, since a tag can only ride on a commit with a change).

### Considered and not done in the continuation

- Repair-history jet chain (`physical_mixed_edits_bound`, `normalized_edits_eta_bound`,
  `density_perturbation_jet_bound` and its three `deriv_*_bound` helpers, `compact_eta_jet_bound`,
  `repairHistory_scalar_jets`, `repairHistory_jets`, `finiteJet_smul`, `mixed_jet_bound`,
  `jetEval`, about 330 lines). Alternatives examined: (a) a parametric-smoothness argument
  Φ(s, η, w) with Φ(·,·,0) = 0 and compactness/mean-value bounds in w — needs differentiation
  under the integral in a vector parameter plus second-derivative bounds, not shorter in Lean;
  (b) reusing the `JetBounds.FiniteJetBound.mul/add` library lemmas — they require an open
  parameter set, while the coefficient jets are only bounded on the compact J, so every
  statement up to the solver would have to move to a thickening; (c) specializing to order 1 —
  the generic-order proofs are already as short as order-1 ones. Not attempted further.
- Inlining `profile_data_bound`, `field_C1_bound`, `cone_tolerance` into the contract: saves
  only their statements (~50 lines) at the risk of slow elaboration in one long proof;
  judged line-level polishing.

### Continuation summary

- Start 10:54, end 11:17 CST 2026-11-30 (server clock as printed by `date`); 9 builds
  (including 4 failing iterations), 0 scratch checks, 2 gates (both PASS).
- Lines: 2,199 → 2,109 (block-repair-6: 2,143; block-repair-final-2: 2,109).
  Overall 3,501 → 2,109 (1.66x); live block 3,067 → 2,109 (1.45x).
- Declarations: base 130 (95 theorems, 35 definitions, incl. the 7 dead) → 112
  (81 theorems, 31 definitions; 6 new theorems: `isOpen_stockCone`, `cone_tolerance`,
  `profile_data_bound`, `repaired_axisHistory_identity`, `density_change_algebra`,
  `density_rate`).

## Final verdict (continuation)

The last two steps removed 56 and 34 lines, down from 100–430 per step before; what is left is
dominated by explicit quantitative estimates that the fixed statement genuinely needs:
O(1/N) control of the modulated densities and fields (periodic-family argument), the moment
solver's first jets, the repair-history jets (value and η-derivative, because the stocks contain
η-derivatives of the histories), the exact shear formulas of the modulation, and the
construction of the true-cone loop. For the largest remaining piece (the repair-history jet
chain) the shorter routes I looked for (parametric smoothness plus compactness, library jet
algebra on open sets, order specialization) each need either a heavier analytic framework or a
refactor of every statement onto open thickenings, and none is shorter on paper. So the
remainder resists mainly because the mathematics is long in this formulation (explicit jet
bounds along an inverse-function construction), not because the budget ran out; further gains
would be line-level (tens of lines), or would need a different global formulation of the
smallness of the repair (e.g. everything stated on an open thickening of J), which is a
multi-hour refactor with uncertain payoff.
