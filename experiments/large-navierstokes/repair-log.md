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
