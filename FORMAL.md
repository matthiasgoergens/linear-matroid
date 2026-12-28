# What Lean proves about the heap algorithms

The model charges one comparison of two occurrence priorities. All
other operations are free. There are no external libraries beyond Lean
4.37.1 and Std. To check the project from its root, run

```sh
lake build
lake env lean Audit.lean
```

For online destructive meld, the [proof map](notes/heaps/MELD_SYNC.md#lean-proof-map)
also covers structural charges and the matching lower-bound family.

## Comparison model

[Comparison.run](LinearMatroid/Comparison.lean) takes a fixed decision
tree and a Boolean oracle `le x y` on occurrence labels. It returns a
query count and a membership mask. Each internal node asks exactly one
question. A leaf returns a fixed mask, with no oracle access.
`Comparison.bound` bounds the count by tree depth even for inconsistent
answers. `Decision.localTo` restricts both arguments of every question
to input labels.

[Comparison.upper and Comparison.intervals](LinearMatroid/ComparisonQuota.lean)
choose one tree **before** quantifying over oracles. Their `Solves`
conclusion requires only totality and transitivity on the ground list.
Ties are allowed. For upper quotas the answer has maximum cardinality
and dominates every independent set. For intervals it dominates every
feasible set of the prescribed size. Dominance means that for every
upward-closed test U the answer contains at least as many members of U
as the competitor does. This includes every threshold cut, even for
priorities without addition. The bounds are 65,536n and 7,776n queries
respectively.

The proof represents a label by the number of input labels at or below
it. `Comparison.represents` proves that this preserves every answer.
If U is upward closed, its members have rank strictly greater than the
size of its complement and all other labels have rank at most that size.
Thus the earlier natural-weight results imply dominance. The interpreter
never computes these ranks.

The separate `Scores` conclusion for the same tree allows signed integer
weights. [Shifting](LinearMatroid/Signed.lean) by a common constant
preserves comparisons and adds equal amounts to equal-size totals.
This proves maximum sum among bases. With negative weights a smaller
independent set can have a larger sum, as happens with the empty set and
a single available element of weight −1. The older natural-weight
theorem also compares sums against smaller independent sets.

[TwoRun.query_correct](LinearMatroid/TwoRun.lean) connects the executable
double-ended heap to the same oracle interpreter. The heap specification
can use any representation of the answers, including the ranks above.

## Statements to inspect first

All names below start with `LinearMatroid.`. Here n counts inserted
occurrences, including the ones that are subsequently deleted.

| Theorem | Input | Conclusion |
|---|---|---|
| [Two.Direct.flat_oracle](LinearMatroid/TwoFlatRun.lean) | Laminar intervals and feasible size | Executable optimisation in at most 35n queries |
| [Two.Direct.oracle_correct](LinearMatroid/TwoExecute.lean) | Arbitrary double-ended heap tree | Executable classification in at most 70n queries |
| [TwoFamily.linear](LinearMatroid/TwoFlat.lean) | Nested or disjoint lower and upper bounds, feasible size k | Maximum weight k-set, depth at most 7776n |
| [TwoFamily.maximum](LinearMatroid/TwoFlat.lean) | Same constraints, any feasible size | Maximum weight basis of largest feasible size, depth at most 7776n |
| [TwoHeap.linear](LinearMatroid/TwoResults.lean) | Destructive melds with minima and maxima, arbitrary final size | Three final sets, combined depth at most 15552n |
| [Decision.offline](LinearMatroid/Decision.lean) | Arbitrary raw word, including unsuccessful pops | Both final bags, depth at most 4096n |
| [Decision.meld](LinearMatroid/Decision.lean) | Tree of insert, pop, destructive meld | Both final bags, depth at most 65536n |
| [Decision.selection](LinearMatroid/Single.lean) | Single quota k | Top min(k,n) elements, depth at most 65536n |
| [Chain.linear_optimal](LinearMatroid/Chain.lean) | Prefix quotas compiled from a word with insertions | Optimal survivors, depth at most 4096n |
| [FamilyRun.correct](LinearMatroid/FamilyRun.lean) | Flat laminar upper quotas | Executable compiler, at most 65536n queries, any weak order |
| [Family.linear](LinearMatroid/Family.lean) | Any list of nested or disjoint upper quotas | Optimal basis, depth at most 65536n |
| [Family.packets](LinearMatroid/Family.lean) | Same list via packets | Optimal basis, depth at most 12585600n |
| [Decision.laminar](LinearMatroid/Decision.lean) | Hierarchical upper quotas | Optimal original labels, depth at most 65536n |
| [LaminarPackets.tree_bound](LinearMatroid/PacketSolve.lean) | Same meld interface using packets of sixteen | Both final bags, depth at most 12585600n |
| [Decision.packet_laminar](LinearMatroid/PacketSolve.lean) | Same quotas via the packet construction | Optimal original labels, depth at most 12585600n |
| [Decision.observations](LinearMatroid/Epochs.lean) | Epochs with valid binomial layouts | Correct reports and final state |
| [Decision.comparison_calls](LinearMatroid/Epochs.lean) | Same, initially empty | Sum of offline and candidate selection depths at most 20480N + 16384d(2 + floor(log₂ k)) |

In the final row N counts buffered modifications, d counts requested
deletions and k counts observations. Lean sets Nat.log2 0 to zero.
The constants are intentionally loose. In particular 12585600 equals
96 times (131072 + 28). They do not estimate implementation speed.

For example, with `open LinearMatroid` the type of the packet quota
result reads, up to namespace qualification,

```lean
∀ (s : Quota.Hierarchy), (Quota.labels s).Nodup →
  ∃ c, Decision.localTo (Quota.labels s) c ∧
    Decision.depth c ≤ 12585600 * (Quota.labels s).length ∧
    ∀ w, Quota.Optimal s w ((Quota.labels s).filter (Decision.execute w c))
```

The order of the quantifiers matters. One finite tree c handles *all*
assignments w of natural priorities on a fixed unweighted input.
Each internal node compares two input labels using ≤, and each leaf
specifies a mask. No outside labels can be queried. Labels must distinguish
insertions. To break equal priorities by insertion order use increasing
labels. The encoding of strict priorities is a proof device. The decision
tree never multiplies or inspects weights. The quota theorem removes the
encoding before comparing objective values. The [comparison proof](#comparison-model) transports this result to
arbitrary totally preordered keys on the finite input.

[Quota.Optimal](LinearMatroid/Quota.lean) includes feasibility, maximum
cardinality, maximum sum of the original natural priorities and simultaneous
dominance at every upper threshold. Feasibility is defined by leaf, disjoint
union and upper capacity, independently of any heap. There is no assumed
optimality oracle. The hierarchy permits arbitrary branching via binary joins.

## Direct recursive implementation

The [port guide](notes/heaps/DIRECT.md) maps the Python functions to Lean definitions.
[Two.Direct.loop_correct](LinearMatroid/TwoDirect.lean) proves the
recursive evaluator correct with at most 35n calls. The public
[heap](LinearMatroid/TwoExecute.lean) and [flat quota](LinearMatroid/TwoFlatRun.lean)
theorems refer directly to the functions that run. Their comparison
oracle is the same Boolean interface as above. The only queries are
in the bounded local sort. This route does not use synthesis.

[Two.Direct.basis_polynomial](LinearMatroid/TwoBasis.lean) takes the
same flat upper quotas as the compiler below. It proves the same
`Comparison.Optimal` predicate for the returned mask, with 35n queries
including rank determination. The [structural work model](notes/heaps/DIRECT.md#structural-work)
also covers building the hierarchy and decoding the mask.

## Executable compiler for laminar upper quotas

[FamilyRun.compile](LinearMatroid/FamilyRun.lean) receives only labels
and capacity rules. It enumerates [finite representatives](LinearMatroid/FiniteWeights.lean)
of the possible weak orders, including ties. At a leaf it searches for
one mask that is optimal for **every** remaining order. Choosing a
particular optimum for each order independently could force unnecessary
queries when several answers tie. [CheckQuota.check](LinearMatroid/CheckQuota.lean)
checks all competitors and upward-closed tests on the finite list.

If no common mask exists, [Problem.search](LinearMatroid/Synthesize.lean)
tries input pairs that split the remaining orders and recursively solves
both branches within the depth budget. Completeness follows by induction
on a witnessing comparison tree. A comparison with a constant answer can
be skipped. Otherwise the search tries that pair. The existence result
from `Comparison.upper` therefore rules out search failure.

The compiled tree runs through `Comparison.run`. The theorem
`FamilyRun.correct` proves both `Solves` and `Scores` for this specific
executable output. The compiler does no queries to the actual oracle.
Its finite search is expensive even on small examples. No polynomial
bound on total work is claimed.

## From a family of sets to a basis

[Family.linear](LinearMatroid/Family.lean) starts with n distinct labels
and any list of rules (membership test, natural capacity). On these labels
each pair of sets must be nested or disjoint. A mask is independent when
the selected labels meet every capacity. No order on the rules is required.

```lean
theorem linear (xs : IDs) (rs : List Rule) (nd : xs.Nodup) (lam : Laminar xs rs) :
    ∃ c, localTo xs c ∧ depth c ≤ 65536*xs.length ∧
      ∀ w, Best xs rs w (execute w c)
```

For nonempty input, `Family.hierarchy` splits off a maximal proper set
containing the first label, using a singleton if necessary. Every proper
constraint lies on one side of this split by laminarity and maximality.
The remaining constraints cap the whole join. The proof transports
feasibility in both directions, accounting for the permutation of labels.
Empty input has a constant answer. Reading the rules and organising them
cost no weight comparisons. No recognition algorithm from an independence
oracle or bound on the machine time of this preprocessing is claimed.

[Family.augment](LinearMatroid/Exchange.lean) derives exchange from
threshold dominance alone. Given independent A and B with |A| < |B|,
assign 2 to A, 1 to B outside A and 0 elsewhere. Comparing with A at
threshold 2 forces every member of A into the answer. Comparing with B at
threshold 1 forces at least |B| selected elements in A ∪ B. Thus some
selected x belongs to B outside A. Heredity gives independence of A ∪ {x}.
Together with `Family.empty` and `Family.hereditary` this verifies the
independence axioms directly on masks.

[Single](LinearMatroid/Single.lean) specialises the hierarchy to one cap.
[Chain](LinearMatroid/Chain.lean) appends a leaf per insertion and caps
the prefix at its new occupancy after each pop. The resulting quotas are
nested. `Chain.exact_bags` recovers both survivors and deletions, including
traces with pops on an empty heap.

## Proof route

1. [Sync](LinearMatroid/Sync.lean) defines exact priority queues by
   removing minima. [Mask](LinearMatroid/Mask.lean) and
   [ForestRank](LinearMatroid/ForestRank.lean) identify labelled survivors
   by the gap between counts below and up to their key. They also recover
   the deleted bag. Sorting in the reference semantics costs the algorithm
   no comparisons because those sorted lists are never supplied to it.
2. [Queries](LinearMatroid/Queries.lean) defines the inductive comparison
   judgement Can. A leaf must give a common answer for every world still
   possible. A query must handle both outcomes and consumes one unit
   of depth. The proof may reason about one consistent world only when
   its choices work for all remaining worlds. Decision.realize turns
   the derivation into existence of an explicit tree with the query
   restriction above, including tie breaking.
3. [Plan](LinearMatroid/Plan.lean) turns a block into its local deletions,
   a pop count and local survivors. The pop count includes local underflows
   that could consume earlier arrivals. [Groups](LinearMatroid/Groups.lean)
   chooses high-rank representatives as maxima of ascending fours and
   low-rank representatives as minima of descending fours, retaining a
   low-rank remainder representative. Round pops up for winners and down
   for losers. [Lifting](LinearMatroid/Lifting.lean) transfers labelled
   membership across the entire suffix. [Volume](LinearMatroid/Volume.lean)
   accounts for rounding and the aggregate number of labels certified.
4. [Residual](LinearMatroid/Residual.lean) removes certified winners while
   retaining pops. For losers, remove their pushes and cancel one later
   pop per removed push, as soon as possible. [ForestReduce](LinearMatroid/ForestReduce.lean)
   proves the tree version with joins on the path to the root.
   In both cases every remaining item's status is preserved.
5. [Evaluation](LinearMatroid/Evaluation.lean) combines the sample tree
   and the answer-dependent residual tree by well-founded induction.
   With 256 insertions per block, the nonrecursive charge is at most
   256n above the base case, and the two recursive sizes sum to at most
   15n/16. All pairs suffice in the base case n ≤ 1024. This gives 4096n.
6. [Flush](LinearMatroid/Flush.lean) and [BatchTree](LinearMatroid/BatchTree.lean)
   prove batching for arbitrary destructive meld trees. A pending buffer
   contains a path and separately rejected side items. Its potential
   reserves both comparisons to close it and space for extra batches
   at a branch. A side rejection never competes with the main path.
   [Branch](LinearMatroid/Branch.lean) and [Meld](LinearMatroid/Meld.lean)
   prove the subsequent certificate and recursion bounds.
7. The independent packet derivation starts with
   [PacketWitness](LinearMatroid/PacketWitness.lean). It proves a 28n
   local comparison budget using only comparisons within groups of 16
   and auxiliary groups of at most 12. [Repack](LinearMatroid/Repack.lean)
   applies this to a batched tree. [PacketPass](LinearMatroid/PacketPass.lean)
   proves the two labelled implications. [PacketVolume](LinearMatroid/PacketVolume.lean)
   proves progress, even with underflows, from the sample rank. With
   B=32768 the large-tree batching pass gives h ≤ n/2048. The combined
   recursive length is at most 95n/96. [PacketSolve](LinearMatroid/PacketSolve.lean)
   closes both calls. The preprocessing comparisons are charged separately.
8. [Select](LinearMatroid/Select.lean) instantiates the offline tree on
   unlabelled buffers and uses it again to select a batch of minima.
   [Sweep](LinearMatroid/Sweep.lean) proves correctness and candidate
   volume for the descending binomial ranks. [Online](LinearMatroid/Online.lean)
   combines both algorithms for an observation. [Epochs](LinearMatroid/Epochs.lean)
   proves the trace and aggregate subroutine bound. The theory and
   implementation are described in [SYNC.md](notes/heaps/SYNC.md).

## Two-sided quotas and double-ended heaps

Start with [TwoFlat](LinearMatroid/TwoFlat.lean) and
[TwoResults](LinearMatroid/TwoResults.lean). The following theorem
charges at most 7776 comparisons per input label.

```lean
theorem linear (xs : IDs) (rs : List Rule) (k : Nat) (nd : xs.Nodup) (lam : Laminar xs rs)
    (feasible : ∃ a : Test, Allows rs (xs.filter a) ∧ (xs.filter a).length = k) :
    ∃ c, localTo xs c ∧ depth c ≤ 7776*xs.length ∧ ∀ w, Best xs rs k w (execute w c)
```

Here each rule specifies a membership predicate and a natural interval.
The pairwise condition is nesting or disjointness on xs. No hierarchy,
comparison oracle beyond pairwise order, solver or batching hypothesis
is required. The returned mask satisfies every interval and has exactly
k selected labels. Its weight sum and every upper threshold count dominate
those of every feasible k-set. In particular, the same bound applies
to ordinary laminar upper quotas by setting all lower bounds to zero.

### Structural results

* [TwoCompileFamily](LinearMatroid/TwoCompileFamily.lean) organises
  unordered rules. A lower bound only becomes active where its entire
  domain is present. [TwoCompileRange](LinearMatroid/TwoCompileRange.lean)
  proves exactly which sizes are attainable by interval intersection
  and addition. [TwoFlat](LinearMatroid/TwoFlat.lean) transfers this to
  masks and handles the empty ground set separately in the solver.
* [TwoExchange](LinearMatroid/TwoExchange.lean) pairs two bases bottom up.
  Switching any subset of the pairs preserves feasibility and size.
  TwoFamily.strongly_orderable and TwoFamily.exchange transfer these
  statements to arbitrary-order lists representing sets of labels.
* [TwoCompileMinor](LinearMatroid/TwoCompileMinor.lean) proves the
  complement rule for bases and the simultaneous deletion and contraction
  rule for any feasible fixing. Laminarity is preserved in both cases.

### From tree compression to a comparison tree

1. [TwoCore](LinearMatroid/TwoCore.lean) evaluates a binary meld and
   batch tree by counting keys below a threshold. A jump in the rejection
   count identifies a rejected label. [TwoCompile](LinearMatroid/TwoCompile.lean)
   compiles quotas to these operations and verifies the weight objective
   against every rival. [TwoCompileHeap](LinearMatroid/TwoCompileHeap.lean)
   relates the counts to the three bags obtained by sorting before each
   pair of deletions. The operational semantics allows empty pops.
2. [TwoPathGroups](LinearMatroid/TwoPathGroups.lean) proves monotonicity
   of local labels between the two extreme inputs and the ordering of
   the two groups that share a batch. [TwoPathHistogram](LinearMatroid/TwoPathHistogram.lean)
   and [TwoPathSummary](LinearMatroid/TwoPathSummary.lean) recover the
   group sizes and threshold counts. [TwoPath](LinearMatroid/TwoPath.lean)
   combines these with [TwoEndpoints](LinearMatroid/TwoEndpoints.lean)
   to replace the whole path by at most six batches for every incoming bag.
3. [TwoBinary](LinearMatroid/TwoBinary.lean) expands arbitrary arrival
   lists. [TwoLocal](LinearMatroid/TwoLocal.lean) charges one query per
   unordered pair on chunks with at most 2B labels and reuses the
   order for every local decision. [Two.compressSix](LinearMatroid/TwoBuffer.lean)
   pools the side decisions into the two detached batches.
   [TwoHeap.path_bags](LinearMatroid/TwoPathBags.lean) shows equality of
   the three labelled bags for every incoming collection of the given size.
   With h closed batches and m pending labels, [TwoBatch](LinearMatroid/TwoBatch.lean)
   maintains Bh + 6m + 12B ≤ 18n. Closing consumes at most 6B, paid for
   by a full buffer or by half the reserve. A fork combines the remaining
   reserves of its children. [TwoHeap.batch_bags](LinearMatroid/TwoBatch.lean)
   proves B(h+6) ≤ 18n for any positive B < n within Bn comparisons.
   Choosing B = 972 gives 54h ≤ n as required by the sampling proof.
4. [TwoSampleBlock](LinearMatroid/TwoSampleBlock.lean) samples positions
   1, 5, 9, … and builds disjoint backward certificates.
   [TwoSampleLift](LinearMatroid/TwoSampleLift.lean) and
   [TwoSamplePlan](LinearMatroid/TwoSamplePlan.lean) propagate them through
   all melds and both kinds of pops. [TwoSample](LinearMatroid/TwoSample.lean)
   gives correctness and the combined 7n/8 bound for both recursive calls.
5. [TwoDelete](LinearMatroid/TwoDelete.lean) removes a certified loser
   without identifying its actual deletion time. Cancel the first minimum
   pop on its path. The proof compares the effect of a single label at
   two thresholds and shows all remaining rejection identities agree.
   [TwoDual](LinearMatroid/TwoDual.lean) reverses comparisons and swaps
   the effective pop counts when fewer than half the labels were rejected.
6. [TwoSolve](LinearMatroid/TwoSolve.lean) proves the recursive theorem.
   [TwoResults](LinearMatroid/TwoResults.lean) supplies the proved batching
   lemma and discharges the solver parameter of each compiler. Completing
   the root separately at both ends recovers all three sets via two trees.
   Their total comparison depth is at most 15552n.

The [algorithm notes](notes/heaps/TWO_SIDED.md) give the mathematical argument and
describe how the Python prototype differs from the Lean construction.

## Soft heaps for two-sided quotas

The [soft-heap guide](notes/heaps/SOFT_TWO.md) traces the first-report invariant,
the scan and both recursive calls. In [SoftSolve](LinearMatroid/SoftSolve.lean),
`LinearMatroid.SoftOrder.raised_heap` and `raised_quotas` discharge the
drain assumption using a static raised-key implementation. The generic
`heap` and `quotas` theorems expose the dependence on drain cost.

## What the laminar checker tests

The assertions in [scripts/check_laminar.py](scripts/check_laminar.py) have universal
Lean counterparts. The random generator and Python interpreter are
outside the proof. A node with many children uses binary joins, which
contribute zero to the batch count.

| Python check | Lean result |
|---|---|
| Incoming slots and exact drop count | [PathCheck.path](LinearMatroid/PathCheck.lean) |
| Sorted path output | [PathCheck.path_sorted](LinearMatroid/PathCheck.lean) |
| Index bounds and both inequalities between sorted outputs | [high_indices and low_indices](LinearMatroid/PacketIndices.lean) |
| Full and sample pop schedules | [full_balance and low_fits](LinearMatroid/PacketCheck.lean) |
| Distinct certificates, correct labels and progress | [check_marks](LinearMatroid/PacketCheck.lean) |
| Preparation and checks together | [LaminarPackets.pass_checks](LinearMatroid/PassCheck.lean) |

The path theorem accepts any incoming bag and distinct local arrivals.
Even a zero-step path satisfies the permutation statement. The literal
sorted equality requires a nonempty path because an untouched incoming
bag can be unsorted. The generator always supplies a nonempty path.

The pass theorem starts with the original tree of batches, distinct labels
and enough elements for each original pop. Either choice of direction
works. Within 28n comparisons one can prepare packets with the exact
original tree on erasure. For every consistent injective priority assignment
the index checks hold throughout the tree. The low-rank sample never
underflows. At the root all marked labels have the certified status. Under
the corresponding rank condition, including equality in both directions,
the proof gives n + 48s ≤ 48(z + 17h), where s counts all sample labels,
z counts marked labels and h counts batches. This uses no small-h hypothesis.
The 28n pays for preparation alone. The sample answer in these statements
is the mathematical reference answer. [solvePackets](LinearMatroid/PacketSolve.lean)
pays for obtaining it recursively and solving the residual instance.

## Other steps in the laminar argument

* [Skeleton.large](LinearMatroid/Skeleton.lean) verifies the explicit
  skeleton count, including short tails, and the largest local input.
  The end-to-end solver uses [Forest.Sized.build](LinearMatroid/BatchTree.lean)
  and [Forest.flushAt](LinearMatroid/Flush.lean) to construct batches
  preserving every threshold, with a buffer potential for the cost.
* [MeldQuota.exact_bags](LinearMatroid/MeldQuota.lean) converts any meld
  tree back into quotas and preserves both output bags. It covers empty
  branches and failed pops. This applies to recursive instances as well.
* [Family.minor_iff and Family.restore_best](LinearMatroid/QuotaMinor.lean)
  prove the flat-list minor rule. Remove the fixed labels and subtract
  the number of fixed winners in each set from its quota. Provided the
  fixed bits agree with an optimum, every optimum of this residual problem
  restores to an optimum. The recursive proof uses the equivalent
  operation on heap outputs and proves label preservation directly.
* [Family.dual_linear](LinearMatroid/DualQuota.lean) yields the same 65536n
  bound for maximum-weight bases of the dual. Dual bases are defined as
  complements of primal bases. Swap the arguments of each comparison and
  complement the leaf mask. A common upper bound on weights is used only
  to prove correctness. The algorithm never computes this bound.

## Scope

* The direct recursive implementation and the earlier finite-search
  compilers coexist. The direct solver uses bounded local sorts, path
  compression and recursion. Its comparison count excludes unweighted
  work. A separate theorem bounds the structural charges by a polynomial.
  The [RAM evaluator](notes/heaps/RAM.md) also meters the local operations and proves
  polynomial bounds on those charges. The fixed prices for straight-line
  blocks are assigned by hand.
* The sorted four-item proof uses direct loser certification on raw words.
  The Python [dual version](shy/shy.py) uses reversal and contraction.
  The [Python packet version](shy/packets.py) uses a carried remainder.
  The full Lean packet theorem uses per-batch rounding and auxiliary minima
  on the low-rank side. The [carried invariant](LinearMatroid/ShyPackets.lean)
  is verified separately. There is no source-level refinement of Python.
* The online theorem assumes a heap-ordered layer representation of the
  current bag at each observation. It proves the sweep, its logical
  remainder, every report, and the comparison charge of the two expensive
  subroutines. Binomial linking, rebuilding the physical forest, minimum
  caching and their amortisation have written proofs and Python tests.
  The Lean charge excludes them. Keys in this interface are natural ranks.
  Use a global strict order for distinct occurrence identities.
* This coverage concerns the heap and quota results. The experimental
  Gabow searches, unrelated lower bounds, probabilistic alternatives,
  structural conjectures and general-matroid programme retain their
  individual scope statements. No unrestricted matroid bound follows.
