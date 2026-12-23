# Existing Lean work on offline priority queues

The sibling checkout `../offline-priority-queue` already contains much of the
heap-specific formalisation in Lean and Mathlib 4.32.0. These are source
references from a read-only inspection, without a rebuild or axiom audit.
The checkout had no Git commit to pin. All paths below start at its
`OfflinePriorityQueue/` directory. The sibling is useful for comparison
without making this project depend on that checkout.

## What transfers to arbitrary matroids?

* **Greedy optimum.** `MatroidGreedy.lean` proves
  `matroidGreedyBasis_upperMaximum` for any Mathlib matroid with a displayed
  finite ground on linearly ordered occurrences. The noncomputable specification
  sorts greatest first and scans for independence. The answer dominates every
  basis in the count above each threshold (`Exact.lean`, `UpperDominates`).
  Uniqueness follows from `IsUpperMaximumMatroidBasis.eq` in
  `OrderedMatroidSoftTrace.lean`. Reverse the order for minimisation.
  This establishes correctness without bounding the cost of sorting.
* **Minor reduction.** `MatroidMinorObjective.lean` proves
  `IsMaximumScoreBase.contract_delete`. Given an optimum B, contract I ⊆ B
  and delete O ⊆ E ∖ B. Then B ∖ I is optimal in the minor provided adjoining
  I preserves score comparisons on sets disjoint from I. The specialisation
  `IsMaximumFiniteGroundWeightBase.contract_delete` handles additive scores.
  The certificates I and O are inputs to the proof.
* **Specification of a soft trace.** `OrderedMatroidSoftTrace.lean`
  defines `OrderedMatroidPrefixFamily` with growing finite grounds, a matroid
  and its optimum at each prefix, and permitted emission positions.
  `OrderedMatroidSoftTrace` requires disjoint batches supported on elements
  inserted so far, silence at other positions and final enumeration.
  For prefix ground G, optimum B and union of batches R, it requires
  G ∖ R ⊆ B and, for nonempty G, **3 |B ∩ R| < |G|**. The denominator
  is the number of insertions, even when the surviving basis is tiny.
  The lemmas `certified_subset_iff_compl_subset_seen` and
  `observed_sdiff_compl_eq_optimum_sdiff_certified` give the equivalent
  deleted-set view. The family supplies the optimum as specification data.
  Growing grounds alone do not guarantee that such batches exist.
  `ExactOrderedMatroidTrace.lean` packages an already exact implementation
  with the required batch laws. Neither definition constructs a good
  presentation for a general matroid.

## Concrete heap results

* `RawMatroid.lean`, `rawMatroid_isBase_finset_iff`, identifies bases with
  feasible survivors for distinct inserted occurrences and no deletion from
  an empty queue (`Model.lean`, `Fresh`, and `RawCanonical.lean`,
  `RawAdmissible`). `ExactDual.lean` gives the order-dual reversed canonical
  pass. `SoftHeap.lean` packages the two final certificates, and
  `Reduction.lean`, `reduceCanonical_length_shrinks`, proves
  3 × residual length < 2 × original length on nonempty canonical inputs.
* `SoftSequenceLinearMeldRefinement.lean`, `linearMeldSoftTrace`, instantiates
  the observable contract for well-formed destructive meld traces with fresh
  occurrences and nonempty exact heaps on deletes. See `MeldMatroid.lean`,
  `MeldPrefixFamily.lean` and `MeldSoftTrace.lean` for the deletion matroid,
  dual survivor matroid and prefix interface. This gives one direction of
  soft certification for these forests. The ordinary two-pass solver does
  not automatically transfer to an arbitrary meld forest.
* `SoftSequenceLinearMeldRaw.lean` specialises the black-box offline theorem
  to a concrete soft sequence heap. See `linearOfflineSurvivors_eq_exact`
  for canonical inputs and `linearOfflineRawSurvivors_isThresholdMaximum`
  and `linearOfflineRawSurvivors_reachable` for fresh admissible raw traces.

## Which work is counted?

The source goes further than the summary of remaining work at the end of
the sibling README. Keep the following bounds separate.

* `SoftSequenceLinearMeld.lean`, `linearMeldWork_le`, bounds rank-list
  comparisons and links by four times the combined input list lengths.
  Individual links can have internal costs.
* For the addressable single-lineage solver,
  `SoftSequenceAddressableSolverCost.lean` proves
  `certifiedOfflineSurvivors_twoPassCost_le`, bounding the recursive
  primal and dual pass counter by 456 times the canonical length.
* `RuntimeRecursiveSolver.lean` proves
  `taggedMarkedExecutableList_toFinset_eq_exact` on fresh canonical traces.
  Its `taggedMarkedAsWrittenWork_le` bounds the recursive comparison,
  store and list operation counter by 744 times the canonical length,
  including preparation, reconstruction and a repeated primal run.
  This is a model of work for a particular solver. It does not bound Lean
  execution time, arbitrary meld workloads or arbitrary matroid optimisation.
