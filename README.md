# Linear comparisons for matroid optimisation

Can every finite matroid be optimised using an expected linear number of
element comparisons on every input? **Open in these notes.** We have neither
a linear algorithm for arbitrary matroids nor a superlinear lower bound.
This is a research record, not a claim to have settled the literature.

[Open research questions](RESEARCH_AGENDA.md) · [Browse the research notes by topic](notes/README.md) · [Alphabetical index](notes/INDEX.md) · [Research log](notes/LOG.md) · [Python prototypes and checks](scripts/README.md)

## Where to start

* [The comparison model](THEORY.md) introduces greedy, verification and sampling.
* [A two-way test](notes/prediction/REPORT_GAME.md) reduces the general question to winning a single partial prediction round under every prior.
* [The winner-only test](notes/prediction/STRICT_GAME.md) needs only two disjoint bases with strict rank inequalities on all proper nonempty subsets.
* [The surplus game](notes/prediction/SURPLUS_GAME.md) lets us contract a temporary set and earn credit for projected losers without guessing any original memberships.
* [Five bases](notes/prediction/WIDE_CAP.md) give a test at rank exactly one fifth, where even the first profitable certificate costs a linear number of comparisons.
* [A changing contraction price](notes/prediction/POWER_SURPLUS.md) rewards splits into pieces of different rank fractions and charges less for contractions at higher ranks.
* [A local test](notes/prediction/PAID_TREES.md) uses short lists of unknown blockers and gives necessary and sufficient budget inequalities for a lower bound.
* [Flat prefixes and strict balance](notes/prediction/FLAT_GAME.md) adds a bound on every prefix of every supported order, even for strategies making a single rare report.
* [The split game](notes/prediction/SPLIT_GAME.md) lets a round group labels without predicting any memberships.
* [Four public bases](notes/prediction/FOUR_REFERENCES.md) suffice for that test with a larger error penalty and a simultaneous prefix guarantee.
* [Connectivity across scales](notes/prediction/CAP_RECORD.md) restricts the test further and gives a separator condition for minor-closed classes.
* [Fresh training](notes/layouts/FRESH_BLOCKS.md) gives expected linear comparisons when suitable partitions limit how far the winner counts move under releases.
* [Hidden vertices](notes/certificates/EDGE_SAMPLE.md) gives a decision test using a reference basis whose improving exchanges break into bounded components after a small deletion.
* [Prediction threshold](notes/repair/REPLAY_LIMIT.md) shows that predicting
  membership with any expected error fraction below (5−√13)/8 suffices
  for exact expected linear optimisation if prediction costs expected
  linear comparisons on every input.
* [Recursive translations](notes/lower-bounds/TRANSLATION_LIFT.md) force
  Ω_R(n^(1+1/(2^R−1))) work for exact optimisation in R comparison
  rounds, even allowing unordered selections at their total quota.
* [Hidden lattice blocks](notes/lower-bounds/LATTICE_ROUNDS.md) show that
  linear work requires Ω(log log n) comparison rounds even to predict
  membership with any fixed advantage over guessing on binary matroids.
* [Thresholded filters](notes/sampling/STAR_FILTER.md) give deterministic
  linear comparisons when both a fixed direct sum of equal-size
  circuits and its dual are excluded as minors.
* [A sample for every surviving order](notes/sampling/UNIFORM_FILTER.md)
  gives deterministic O(n log₂(2t)) comparisons when the direct sum
  of t parallel pairs is excluded as a minor.
* [First spanning times](notes/general/SPAN_FORECAST.md) give deterministic
  O(n + r log₂(r+1)) comparisons for a sorted rank-r optimum and
  [an exact adversary test](notes/general/SPAN_FORECAST.md#an-exact-lower-bound-target)
  for the general unordered problem.
* [Forecasting the remaining gaps](notes/general/GAP_FORECAST.md) gives exact
  deterministic O(n log₂(2+log₂(n+1))) comparisons on every matroid and
  the same bound for n set maxima on n keys.
* [Counting future splits](notes/general/FUTURE_TREES.md) gives exact optimisation in expected
  O(n H log₂(2H)) comparisons on every matroid, H = 1 + log* n.
  [Prediction and repair](notes/repair/PREDICT.md) explains how a sufficiently good guess would imply linear comparisons.
* [Frontier repair](notes/boundaries/FRONTIER_REPAIR.md) gives exact expected
  O(n log₂(2+K)) further comparisons after any transcript. K counts the
  most independent parallel pairs available together at one prefix.
* [One count per key](notes/general/GROUP_FUTURE.md) predicts a basis on V occurrences
  of m keys in O(m H log₂(2HV/m)) comparisons for any fixed error fraction,
  H = 1 + log* m. It also weakens the batch-gain target for linear comparisons.
* [Square-root repair](notes/repair/ROOT_REPAIR.md) recovers a batch of bases in
  expected O(n H log₂(2H)) comparisons for total rank or count error O(n),
  even with unbounded copies. [Combined passes](notes/repair/HYBRID_PASSES.md)
  give the density-dependent bound for larger batches.
* [Repairing signed errors](notes/batches/SIGNED_JUMPS.md)
  handles real-valued submodular functions in expected O(n H log₂(2HD) log₂(2D))
  comparisons, with at most D strict marginal drops per key along a chain.
* [Short witnesses](notes/projections/SMOOTH_COLOURS.md) give expected O(n log₂(2H))
  comparisons when releases of any fixed size cover a fixed fraction on each
  remaining minor. A universal coverage guarantee on two-base inputs would
  imply linear comparisons by a separate recursive argument.
* [The exact sampling law](notes/sampling/FILTER_LAW.md) counts Karger rejections by sample rank and size.
  [Two-outsider tests](notes/projections/CLASS_VARIATION.md) handle hidden layouts with one independent crossing.

## Papers, algorithms and proof guides

* **[Research status and next questions](STATUS.md)** — results, proof
  boundaries and progress on the named conjectures.
* **[Linear-Time Selection under Laminar Quotas](paper/laminar.pdf)**
  — a self-contained paper with the algorithm, examples and proof.
  [LaTeX sources and proof guide](paper/) · [Extended draft](paper/selection.pdf) · [Publication plan](paper/PLAN.md).
* **[Executable elementary solver in Lean](notes/heaps/DIRECT.md)** — the recursive
  [Python algorithm](scripts/two_sided.py) ported to Lean with correctness and
  a 35n comparison bound for basis selection. The [metered version](notes/heaps/RAM.md)
  proves **linear total charged work** for operation trees and quota
  trees, including empty operations. Try [LinearDemo.lean](LinearDemo.lean).
  Flat rules and compatible DAG inputs have separate polynomial bounds.
* **[Random pivoting](notes/heaps/PIVOTS.md)** — tight worst-case expected bound
  Θ(n min(h, log n)) for depth h, with a balanced binary counterexample.
* **[Dual melds and Higgs lifts](notes/heaps/MELD.md)** — an open heap represents
  a quotient pair. Two finite obstructions separate the quota class
  from closure under ordinary truncations.
* **[Beyond quota trees](notes/structure/QUOTIENTS.md)** — substituting matroid blocks,
  what a pair of endpoint bases forgets across a cut, and a two-heap
  problem for truncation and dual truncation.
* **[Unordered substitution](notes/structure/PORTS.md)** — combining graphic and quota
  algorithms through interchangeable slots, with a Lean rank proof.
* **[Live elements across cuts](notes/boundaries/BOUNDARY.md)** — a comparison bound
  for all matroids, two-basis residuals over finite fields, and a sorting
  obstruction even for graphic matroids.
* **[Which comparisons still matter?](paper/components.pdf)** — exact
  fixed-round comparisons and a decomposition into independent matroid
  problems after a partial order. [Proof guide and Lean links](notes/exchanges/SWAP_COMPONENTS.md).
* **[Deferred comparisons](notes/boundaries/DEFERRED.md)** — how the width of a partial
  order determines the exact number of internal comparisons needed
  after a two-star summary.
* **[Continuation queries](notes/boundaries/CONTINUATIONS.md)** — which contractions
  an outside block can request, connected-set maxima in a graph, and
  the limits of sorted-row selection.
* **[Spoke summaries](notes/boundaries/SPOKES.md)** — graph Cartesian trees, paying for
  the exterior and a tight preprocessing tradeoff on spiders.
* **[DAG quotas](notes/heaps/DAG.md)** — compatible splits still admit 35n queries.
  A single shared leaf can otherwise defeat every comparison-only solver.
* **[Splits and shared heap views](notes/heaps/SPLITS.md)** — rank-one splits force
  sorting complexity. Shared deletion has an equivalent matching
  formulation and can break greedy optimality even without empty pops.
* **[Comparison model](FORMAL.md#comparison-model)** — a Boolean oracle on
  pairs of labels, a proved query count, and optimality for every weak
  order. The same trees maximise signed integer sums among bases.
* **[Soft heaps for the double-ended problem](notes/heaps/SOFT_TWO.md)** — an alternative
  Lean proof using first reports from static soft min-heaps on unsorted
  batches, with a [Python implementation](scripts/soft_two.py).
* **[Lower and upper quotas](notes/heaps/TWO_SIDED.md)** — Lean proves 35n
  comparisons for [flat lists of laminar intervals](LinearMatroid/TwoFlatRun.lean)
  and 70n for the [three final sets of a shy double-ended meldable
  heap](LinearMatroid/TwoExecute.lean). See the [proof guide](FORMAL.md#two-sided-quotas-and-double-ended-heaps),
  [path lemma](notes/heaps/TWOPATH.md) and [Python prototype](scripts/two_sided.py).
* **[Laminar matroids in Lean](FORMAL.md#from-a-family-of-sets-to-a-basis)** — a deterministic
  bound of 65,536n weight comparisons from a list of nested or disjoint
  quotas, with [exchange](LinearMatroid/Exchange.lean) and the selection
  and shy-heap special cases.
* **[Lean theorems and proof guide](FORMAL.md)** — linear comparison
  trees for raw heap evaluation, destructive melds and hierarchical
  quotas. Includes separate sorted-block and order-statistic proofs.
* **[Sparse samples for arbitrary two-ended trees](notes/heaps/DESCENT.md)** —
  an O(n^(1/3)) terminal sample certifies at least a quarter of the labels.
  [Lean comparison proof](LinearMatroid/Descent.lean).
* **[Online Sync Heap with destructive meld](notes/heaps/MELD_SYNC.md)** — O(n + d log(1+k))
  across multiple queues. Lean checks the [costed runs](LinearMatroid/MeldQueues.lean)
  and a [matching worst-case family](LinearMatroid/MeldTight.lean) on one queue.
* **[Online Sync Heap without soft heaps](notes/heaps/SYNC.md)** — binomial rank
  sweep, online analysis, [implementation](shy/sync_heap.py) and tests.
* **[Elementary shy-heap evaluation](shy/README.md)** — a written linear-time
  argument without soft heaps, a Python implementation and reference
  checks. The Lean theorems bound weight comparisons.
* [Hierarchical quotas](notes/heaps/LAMINAR.md) — deterministic linear comparisons
  for laminar matroids via complementary packet certificates.
* [Sparse local ranks](shy/SPARSE.md) — compression that provably leaves
  some local deletion identities undecided.
* [Arbitrary packets](shy/PACKETS.md) — deterministic compression with
  two-sided rank certificates, plus [bin sampling](shy/BINS.md) and
  [partial Quicksort alternatives](shy/PARTITION.md).
* [Gabow experiments](gabow/README.md) — exhaustive binary verification
  through rank 7 and all complementary pairs in Larson’s rank-9 example.
* [Open problems in the literature](OPEN_PROBLEMS.md) — comparison bounds,
  prescribed exchanges, cyclic orderings, basis packing and excluded minors.
* [Open problem — Grace–van Zwam Hypothesis 4.2](notes/structure/HYPOTHESIS.md).
  Prove or refute the structure conjecture, starting with the binary case.
* [Minor-closed classes](notes/structure/MINORS.md) — reduction to k-connected members,
  deterministic linear comparisons for regular matroids and bounded
  branch-width, and a conditional extension to proper binary subclasses.
* [Problem, reductions and bounds](THEORY.md) — verification, sampling,
  two complementary bases, easy classes, and a lower bound per component.
* [Superlinear bounds for local solvers](notes/lower-bounds/LOCAL.md) — even arbitrary
  deductions from unordered local optima require Ω(n^{3/2}) participation
  on the original matroids and Ω(n log n) with certified minor operations.
  These are also comparison bounds for self-contained calls.
* [Binary comparison lower bounds](notes/lower-bounds/BINARY.md) — proposed direct decision-tree
  bounds of (2−o(1))n deterministic and (3/2−o(1))n Las Vegas comparisons.
  These are written arguments, outside the Lean development.
* [Positive results](notes/heaps/UPPER.md) — a global pivot solves the binary examples.
  One-sided certification plus sampling gives expected linear comparisons
  for laminar matroids and trees of truncated direct sums of easy blocks.
* [Heap evaluation and soft heaps](notes/heaps/HEAPS.md) — Matthias Görgens's example,
  his observable interface, and what a simpler implementation would need.
* [Local certificates and their limits](notes/lower-bounds/COVERS.md) — a weighted overlap
  bound and a binary family where even adaptive tests on half-size
  restrictions certify only a vanishing fraction at linear participation.
  Even on evolving certified minors, constant-fraction progress this way
  requires Ω(n log n) participation.
* [Existing Lean work](notes/structure/PRIOR.md) — where to find the separate heap solver,
  matroid proofs and cost models in the sibling checkout.
* [Lean declarations and trust boundary](#lean) below.

The most useful distinction is between **finding** a certificate and
**using** one. We know how to filter against any fixed candidate basis in
expected linear comparisons. We can also combine many local filters safely.
The missing step for unrestricted matroids is finding enough informative
filters at small total cost.

## Lean

This repository uses Lean 4.37.1 and its standard library only. From here run

```sh
lake build
lake env lean Audit.lean
lake env lean -s 65536 DirectDemo.lean
lake env lean Demo.lean
```

The second command prints the axioms of the main results. No local checkout
of Mathlib or of the sibling project is required.

[DirectDemo.lean](DirectDemo.lean) runs the [recursive implementation](notes/heaps/DIRECT.md)
on heaps and laminar quotas, including a 4,376-label example.
[Demo.lean](Demo.lean) runs three earlier examples. The proofs refer directly to
the executable definitions.

* [FamilyRun.correct](LinearMatroid/FamilyRun.lean) covers the compiler
  for nested or disjoint upper quotas. The example compiles four labels
  with at most one of the first two and at most two overall, then reuses
  the tree for three different comparison oracles. Compilation enumerates
  weak orders and candidate masks. Use small examples.

* [TwoRun.correct](LinearMatroid/TwoRun.lean) covers arbitrary operation
  trees with distinct labels. Build the two completion programs once
  without weights, then run them with any weights. For the five-label
  example, weights `[9,1,7,3,8]` give minima `[1,3]`, survivors `[2,4]`
  and maxima `[0]` in 14 comparisons. All equal weights take 12.
  The 15,552n bound applies to queries on the supplied weights.
  [Synthesis](LinearMatroid/Synthesize.lean) enumerates weak orders and
  searches for comparison trees, so keep examples small. The recursive
  solver proves search succeeds. The resulting trees may ask different
  questions from that solver.
* [SoftOrder.certificates](LinearMatroid/SoftRun.lean) implements the
  [soft-heap](notes/heaps/SOFT_TWO.md) grouping and scan directly. On a legal drain
  that reports 7 together with 0, the representatives are 0 and 3.
  Rejecting representative 0 marks only 0. The bound of 3n comparisons
  covers grouping and scanning. The drain and the sample answer are
  supplied separately. This example does not execute the full recursive
  soft-heap solver.

| File | Main results in namespace `LinearMatroid` |
| --- | --- |
| [Decision.lean](LinearMatroid/Decision.lean) | `Decision.offline`, `Decision.meld`, `Decision.laminar` |
| [PacketSolve.lean](LinearMatroid/PacketSolve.lean) | `LaminarPackets.tree_bound`, `Decision.packet_laminar` |
| [Epochs.lean](LinearMatroid/Epochs.lean) | `Decision.observations`, `Decision.comparison_calls` |
| [Shy.lean](LinearMatroid/Shy.lean) | `Shy.from_empty`, `Shy.scaled_scan`, `Shy.gap_lift` |
| [ShySize.lean](LinearMatroid/ShySize.lean) | `Shy.lift_count`, `Shy.pass_bound`, `Shy.total_size` |
| [Cover.lean](LinearMatroid/Cover.lean) | `Rank.smaller`, `restrict_take`, `greedy_rank`, `cover_safe`, `cover_bound` |
| [Reduction.lean](LinearMatroid/Reduction.lean) | `two_covers`, `total_size`, `resident_excess`, `credit_step` |
| [Gabow.lean](LinearMatroid/Gabow.lean) | `Gabow.cut_iff`, `Gabow.checkCut_iff`, `Gabow.graded_search_iff` |
| [Separation.lean](LinearMatroid/Separation.lean) | `split_loss`, `small_side`, `pass_cost`, `pass_quarter`, `both_passes`, `quotient_take` |
| [SignProbe.lean](LinearMatroid/SignProbe.lean) | `Probe.mean_reads`, `reveal_growth`, `iter_growth` |
| [Barrier.lean](LinearMatroid/Barrier.lean) | `rejection_bound`, `barrier`, `productive_step`, `progress_bound` |

`Rank` takes the empty rank, unit increments and diminishing returns as
hypotheses. On a finite ground these hold for the ordinary matroid rank.
Masks are predicates. Read the input list as a permutation from heaviest
to lightest, so the suffix at an occurrence consists of its cheaper rivals.
`takeItem` is the rank-increment characterisation of greedy membership.
The list is a specification device. Giving it to a real algorithm would
give away the sorted order. Interpret counts as set sizes on duplicate-free
lists. Repeated entries in a list of **tests** are allowed.

The [progress lemmas](LinearMatroid/Progress.lean) also check the local
inequalities in the one-sided reduction. The complete algorithmic and
expectation arguments are written proofs in [UPPER.md](notes/heaps/UPPER.md).

The general-matroid reduction lemmas prove certificate implications and
counting arguments. They leave test construction, generic greedy
optimality and duality outside their scope. The [heap proofs](FORMAL.md)
separately establish decision-tree bounds for the stated classes.
`two_covers` takes coverage by the two greedy scans as a hypothesis.
`resident_excess` assumes inclusion of hard deletions in reports.
`barrier` assumes rank bounds, whose probabilistic existence proof is in
[COVERS.md](notes/lower-bounds/COVERS.md). These are ordinary theorem parameters, not postulates.
No claim about Lean wall time follows from an abstract count.
