# Block "degeneracy" rewrite log

Start: Thu Nov 26 12:10:46 CST 2026

Counters (updated as I go): full builds / gates: 1 (base gate); scratch checks: 0.

## Base gate

`block_gate.py degeneracy base`: BLOCK GATE PASS, block lines 6907, file 9812 lines, build 101 s.

## What the block proves and how the current proof goes

H = pair graph of base size L and depth D: layer 0 is `Fin L`, layer i+1 is the set of 2-subsets of
layer i, each vertex of layer i+1 joined to its two members. Connected, bipartite (level parity),
2-degenerate (top level vertex has at most 2 neighbours), and a vertex of degree > 2 on both sides.
Lower bound: host = bipartite double of the cube {0,1}^d, left word ~ right word iff Hamming
distance <= r = floor(tau d), tau = (sqrt 3 - 1)/2. Keep each vertex independently with
probability p = 2^(-beta d), beta = midpoint of an entropy window [kappa + tau log2 3, 2 h(tau) - 1]
(width log2((97+56 sqrt 3)/192)/4 ~ 0.0038). With positive probability: (a) no "bad layer" event
(some parent array of size |layer i| and an injective, fully retained child array whose
conditional entropy given the parents is <= beta - slack); (b) retained vertices <= 3 E; (c)
retained edges >= E[edges]/2. Then the retained graph is H-free: in a copy of H, every layer
step has conditional entropy > beta - slack, while the pair-type entropy inequality bounds it by
kappa + log2 3 * (mean disagreement <= tau) + (Phi_{i+1} - Phi_i)/2 + error; summing over D
layers telescopes to D * width/4 < 1/2, contradiction for D * width/2 > 1. Edge count
~ p^2 2^d |ball| = 2^{(1 - 2 beta + h(tau)) d} beats n^{3/2+eps} with n ~ p 2^d.

Map of the code (line numbers of the base file):
- 2615-3134 numerics of the window, entropy inequality `pairTypeEntropy_bound` (160), base-size
  and depth choice.
- 3159-3461 parent systems, pair layers, pair graph, connectivity.
- 3467-4496 Hamming words, pair types, profile counting machinery (equivalences between
  profile classes and products of powersetCard), conditional entropy and its empirical bound.
- 4502-4982 Bernoulli retention measure, Hamming balls; 4990-5417 host, edge sums, copies.
- 5423-5986 expected retained edge lower bound (binomial mode, entropy of a ball), 551 lines.
- contract 6059-9749: bipartite/2-degenerate/degree (6072-6329); bad-layer probability
  (6656-7424, of which 6713-7178 is the count of low-entropy child arrays by profile classes);
  edge lower tail by Chebyshev (7424-8060, variance 7465-7913); H-freeness (8060-9288: mean
  disagreement <= r/d 8113-8613, telescoping 8653-9271); assembly (9284-9749).

## Arguments considered

1. Product-weight count of low-entropy child arrays (replaces the method of types with explicit
   profile classes). For a fixed parent array and a profile theta (per coordinate and pair type,
   the number of children with bit 1), the product distribution Q_theta with bit probability
   theta/g sums to 1 over all child arrays, and Q_{profile(y)}(y) = 2^{-C * sum_i H_i(y)}.
   Hence #{y : entropy <= t} <= #profiles * 2^{C d t}. Reaches the old statement exactly.
   Replaced the profile-class equivalences (booleanWordsOfWeight, ClassificationFiber,
   classifiedBooleanWords, pairChildArraysOfProfile and their Equivs, about 420 lines) and the
   inline count (466 lines) by four lemmas (about 170 lines). Tag block-degeneracy-1, gate PASS,
   block 6907 -> 6244.
2. Binomial mode bound. `C(n,k) >= exp(n h(k/n))/(n+1)` was proved inside the expected-edge
   lemma by a 370-line chain (mode monotonicity in four nested lemmas, separate pmf def). New:
   one 85-line lemma, unimodality by one ratio identity, sum = 1 by `add_pow`, the term at the
   mode equals C(n,k) e^{-n h} by the lemma of step 1. Tag block-degeneracy-2, gate PASS,
   block 6244 -> 5923.
3. Disagreement by pair type. The mean parent-child disagreement was an expectation under a
   "kernel" structure with without-replacement masses; it is now defined directly as
   g0/C z0 + g1/C (1 - z1) + g2/(2C), which is literally what the entropy inequality uses, and
   the bound "mean disagreement <= r/d" for an embedded copy follows from a pointwise identity
   for the mismatches of one pair (4 lines by cases on the three bits) and summing. Removed
   BinaryPairKernel, pairCoordinateKernel, empiricalAverageDisagreement, mismatch-count defs and
   a 434-line inline proof. Tag block-degeneracy-3 (first gate run failed on locality because
   I deleted blank/namespace lines that sit in gaps between the block ranges; kept them, gate
   PASS), block 5923 -> 5433.
   Lesson: the gate's exit code does not stop a shell chain; check for BLOCK GATE PASS before
   committing. A local check of the diff hunks against the ranges (Scratch_loc.py) avoids a
   wasted gate run.
4. H-freeness of the retained host. The 746-line chain of nested wrappers (each restating
   20 lines of hypotheses) became four top-level lemmas: the telescoping contradiction, the
   distance of an embedded parent-child edge, the per-layer entropy upper bound (sum of the
   per-coordinate inequality over coordinates in one `simp only` + `nlinarith`), the per-layer
   lower bound from the exclusion event, and the assembly (about 200 lines). Same mathematics.
   Tag block-degeneracy-4, gate PASS, block 5433 -> 4883.
5. Edge lower tail. Same Chebyshev argument, but the second moment is computed in one pass:
   integral of X^2 as a four-fold sum, pointwise bound p^4 + [l=l'] p^3 + [r=r'] p^3 +
   [e=f] p^2 for two edges, four sums by existing neighbour-count lemmas. 583 -> 150 lines; the
   module build time fell from 75 s to 30 s (the old variance proof was the slow part). Tag
   block-degeneracy-5, gate PASS, block 4883 -> 4438.
6. Bad-layer union bound: three nested haves (302 lines) -> two top-level lemmas (95 lines);
   same bound. Tag block-degeneracy-6, gate PASS, block 4438 -> 4231.
7. Pair-type group sizes. g0 = C(n-k,2), g1 = C(k,2) were proved through an explicit Equiv with
   a powersetCard and support finsets; now one bijection lemma `card_pairs_within`, and
   g2 = C(n,2) - g0 - g1. 220 -> 70 lines. Tag block-degeneracy-7, gate PASS, block 4231 -> 4080.
   (Locality again: when a rewritten declaration is followed by a deleted one across a gap of
   blank lines, keep the last line of the old declaration identical so the diff splits the hunk.)
8. Degree > 2 on both sides: 200-line nested proof -> one 70-line lemma (same witnesses: base
   vertex 0 with neighbours {0,1},{0,2},{0,3}; pair {0,1} with neighbours 0, 1, {{0,1},{0,2}}).
   Tag block-degeneracy-8, gate PASS, block 4080 -> 3948.
9. Side lemma for embedded layers (138 -> 35 lines: adjacent vertices on opposite sides plus a
   Bool fact by `decide`) and connectivity of the pair graph (97 -> 30 lines, reuse of the
   parent-child adjacency lemma). Tag block-degeneracy-9, gate PASS, block 3948 -> 3779.

## Closeout (2026-11-27, written by the closeout run, not by the rewriting run)

- The rewriting run was cut off by the account's usage limit at about 13:08 CST on 2026-11-26
  (HTTP 429), about 58 minutes after its start and two minutes after the step-9 gate. It did not
  stop on its own. After step 9 it only tried one more lemma in the untracked `Scratch.lean`
  (a shorter proof of the expected-retained-edge entropy lower bound); that attempt was never
  gated and is not part of the result. The untracked `Scratch*` files are left as they were in
  the block working copy.
- Final version: `block-degeneracy-final` = `block-degeneracy-9` = commit `2a16859`. Its block gate
  passed on 2026-11-26 13:06:37 CST (G1–G4, contract fingerprint, locality); that is the original
  run's gate, not re-run here for the block copy.
- Merged into the main working copy (merge commit `8d0775e`, tag `b4-all-blocks`), where the file
  gate was re-run on 2026-11-27: PASS, five headline fingerprints unchanged, axioms only
  {propext, Classical.choice, Quot.sound}, clean build 48 s, 0 warnings.
- Effort: 10 block-gate runs (base + steps 1–9; one extra failed locality attempt at step 3), about
  58 minutes of wall time. Token count unknown (the run ended on the usage error before reporting).

## Verdict

Block 6,907 -> 3,779 lines (1.83x); file 9,813 -> 6,685 lines (metrics.py count), 9,054 -> 5,904 code lines.
Stopped at the user's request, close to where the run was cut off. This is **not** a finding that
the block cannot be compressed further, and the ideas were not used up: each of the last steps
still removed 130–200 lines, and the remaining large pieces (expected retained edge count, the
bad-layer count, the assembly) were not yet rewritten.

## Continuation (2026-11-30)

Start: Mon Nov 30 10:55:04 CST 2026. Resume point block-degeneracy-9, block 3779 lines.

10. Expected retained edges: the entropy lower bound went through a Hamming-ball lemma and back
    to the binomial sum; now C(d,r) <= sum directly (150 -> 40 lines). Tag block-degeneracy-10,
    gate PASS, block 3779 -> 3670. (This was the attempt left in Scratch.lean at the cut-off.)
11. Existence of a dense H-free retained host: the 520-line nested have (failure-bound def and
    event def, tendsto of the bound to 2/3, union of three events, padding) is one top-level
    lemma: each failure probability is eventually below a fixed fraction (filter_upwards on three
    `Tendsto` facts), then the existing pieces. Deleted manuscriptSamplingFailureBound/Event.
    Tag block-degeneracy-11, gate PASS, block 3670 -> 3335.
12. Contract proof: the 420-line body (iso transfers of bipartiteness and 2-degeneracy, power
    bound, doubling, bracket, transfer) is a 110-line assembly plus one 50-line power lemma.
    Tag block-degeneracy-12, gate PASS, block 3335 -> 3048.
13. Edge count <= edge count of the induced host by an injection into the edges of the host mapped
    to the vertex type (the bijection was only used as an inequality), short proofs of the growth
    of exp(rd)/(d+1) and of the shared-left four-fold sum. Tag block-degeneracy-13, gate PASS,
    block 3048 -> 2911.
14. Hamming ball size: difference sets / flips / an Equiv / fibres (130 lines) -> one
    `card_nbij'` onto subsets of size <= r plus the fibre count by size (35 lines). Tag
    block-degeneracy-14, gate PASS, block 2911 -> 2810.
15. Choice of the base size L: two `eventually` facts and the crude bound
    log(C(L,2)+1) <= 2 log L <= 2L instead of the sqrt bound (99 -> 40 lines). Tag
    block-degeneracy-15 = block-degeneracy-final-2, gate PASS, block 2810 -> 2749.

Tried and given up in the continuation: removing the `maxHeartbeats 400000` option on the
per-coordinate entropy bound (not possible: that line sits in a gap outside the block ranges, as
does the 3200000 option on the contract). Not attempted: shortening `pairTypeEntropy_bound` (163
lines, already rewritten by another run), the certified window identity (62 lines), the measure
lemmas (about 150 lines of short wrappers) — each would save at most 30-60 lines.

Continuation end: Mon Nov 30 11:12 CST 2026 (start 10:54 by the machine clock). Six block gates
(steps 10-15), all PASS on the first run, 16 scratch checks. Scratch files deleted.

## Final verdict (continuation)

Block 6,907 -> 2,749 lines (2.5x); 170 declarations -> about 156 (87 theorems, 69 definitions:
many former nested `have`s are now top-level lemmas, but the profile-class, kernel, Hamming-flip,
sampling-failure and binomial-pmf definitions are gone). File 9,812 -> 5,654 lines.

What remains resists mainly because the mathematics is long, not because the budget ran out.
The remaining 2,750 lines are the actual research argument, each step now close to its natural
length: the numerical window with its exact identity (sqrt 3 makes the window positive by a
closed form; a cruder rational tau leaves a window of about 0.003 that would need certified
log 3 and log 5 bounds, so it is not shorter), the pair-type entropy inequality (Gibbs with
tangent lines and a sum-of-squares certificate), the product-weight count of low-entropy child
arrays and the union bound, the binomial entropy lower bound, the Chebyshev second moment for
the retained edges, the telescoping H-freeness argument, the pair-graph combinatorics and the
asymptotic assembly. Shorter routes looked for and rejected: a plain deletion/first-moment
argument (the 2-degenerate densities give exactly exponent 3/2, so no epsilon); replacing the
Bernoulli measure by fixed-size sampling or by a mixed moment E[XV] (no fewer lines than the
150-line Chebyshev proof); dropping the vertex-count event (the edge count is correlated with
the vertex count, so some second moment is needed). The last steps each saved only 60-140
lines and the remaining candidates are 30-60-line polishing jobs, which is where the brief says
to stop.
