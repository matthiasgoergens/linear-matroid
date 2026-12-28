# Linear comparisons for laminar lower and upper quotas

**Theorem ([Lean proof](../../LinearMatroid/TwoFlatRun.lean)).** Let n distinctly labelled items have
weights, and impose lower and upper cardinality bounds on any laminar
family of sets. For any prescribed feasible size k, a maximum-weight
feasible k-set can be found deterministically with at most **35n**
weight comparisons. This includes the maximum feasible size. Infeasibility
and the attainable sizes can be determined without weight comparisons.

The [Lean port](DIRECT.md) and [Python implementation](../../scripts/two_sided.py) use no soft heaps. Only pairwise
comparisons of original items are charged. Resolve ties consistently by
label. When reversing the order, reverse the tie breaker too. The exact
constant assumes a comparison of strict keys costs one unit. For a
weak-order oracle on weights use the label order to choose which direction
to query, so that equality goes to the desired branch.

## Why this is a matroid problem

The bases are the feasible k-sets. The feasible sets of all sizes need
not be hereditary. Pair common elements with themselves. For two bases,
pair unmatched elements of opposite colours bottom up at every node,
passing the remaining single colour up. All surplus vanishes by the root.
Every pair leaving a subtree points in the same direction across its
boundary, so exchanging any subset of pairs changes the count in that
subtree monotonically between the two feasible endpoints. This proves
strong base orderability. See [TwoExchange](../../LinearMatroid/TwoExchange.lean).

Taking complements changes [L,U] on a set of size m to [m−U,m−L].
Fixing items in or out removes them and subtracts the number fixed in
from both bounds, clipping to the remaining size interval. Use intersection
with that interval, reporting infeasibility if it is empty.

## Compile to a destructive double-ended heap

Build the inclusion tree, adding a root and singleton leaves as needed.
Intersect duplicate intervals. Compute the attainable size interval bottom
up by summing child intervals and intersecting with the local interval.
All intermediate integer sizes occur because sums of integer intervals
are intervals. Set the root interval to [k,k].

Each subtree returns accepted, rejected and live items. Meld the child
live bags and insert any fresh items. If child acceptances total a and the
resulting live bag has size b, the size interval before this node's quota
is [a,a+b]. For the new interval [L,U], reject a+b−U minima and accept
L−a maxima. Leave the U−L middle items live. Each label has one route
upwards until decided. All operation counts are independent of weights.

**Correctness.** For every attainable size j the accepted items plus the
j−L heaviest live items form the lexicographically best feasible j-set
in decreasing key order and maximise its weight. At a join, for any
allocation of cardinalities the child optima suffice by induction.
Beyond the compulsory child acceptances, choices are prefixes of child
live lists in decreasing order. Taking the globally heaviest required
number respects all those prefixes. Intersecting with [L,U] just fixes
the first L−a additions and rules out all additions after U−a. This
also proves the claim for singleton leaves. At the root no live items
remain.

Conversely, every successful destructive tree of such batches defines
effective quotas. Give each subtree with m labels, A total maximum pops
and D total minimum pops the interval [A,m−D]. The compilation above
reproduces its counts. Thus the algorithm can recurse on arbitrary batch
trees ending with no live items. Swapping min and max counts and reversing
the key order exchanges the two decision classes exactly. Orient each
recursive call so the number d of minimum pops is at least n/2.

## The algorithm

The [executable proof](DIRECT.md#why-35n-comparisons-suffice) uses
B = 4,096, groups of eight and merge sort. It charges comparisons and batch rounding
together. The following earlier decision-tree proof uses groups of four
with simpler accounting.

Use B = 972. If n ≤ B, compare every pair and simulate. Otherwise apply
the [six-batch lemma](TWOPATH.md) to obtain h ≤ 18n/B = n/54 batches.
The lemma preserves every final status for this order. Keep the original
instance for the residual solve. Every batch's fresh arrivals belong to
one local calculation of at most 2B items and can already be sorted from
its comparison table. A batch's incoming child outputs can be arbitrarily
large and **are never sorted by this step**.

For each batch, let K be the number of minima rejected and N the live
size after both ends have been processed.

1. Sample fresh arrivals at sorted positions 1, 5, 9, …, using one-based
   indices. Meld the sampled child outputs with those representatives.
2. Reject floor(K/4) minima in the sample. Accept enough maxima to leave
   exactly ceil(N/4) live items. This is a schedule computed from sizes.
3. Recursively solve the sample to obtain its final rejected labels.
   If the first representative is rejected, mark that label. For each
   other rejected representative mark it and the **three items immediately
   preceding it** in the same fresh-arrival list.
4. Delete all marked labels from the original oriented quota problem,
   leaving its absolute bounds unchanged on the remaining labels.
   Recompute attainable sizes and solve recursively. Return its accepted
   set, complementing on the original ground set if the call was reversed.

In particular, **the sample max count is determined by the desired output
size**. Rounding both pop counts independently would miss the argument
below. No sentinels are necessary.

## Why a sample rejection certifies four labels

Fix any initial segment of the strict key order. Write q and p for its
full and sample live counts at a boundary. Maintain q ≤ 4p. Each consecutive
group of up to four arrivals contributes its minimum, so the inequality
holds on fresh arrivals. Meld adds the inequalities. With Q,P denoting
total pre-pop sizes, K+N ≤ Q ≤ 4P implies

    floor(K/4) + ceil(N/4) ≤ P.

Thus all sample requests are legal. The live-count invariant propagates
through both kinds of pops since

    min(N, (q−K)₊) ≤ 4 min(ceil(N/4), (p−floor(K/4))₊).

Follow a sampled y eventually rejected by a minimum pop. At a prior batch
on its path, y stays live. Take the initial segment **strictly below y**.
After the sample minimum pops, fewer than ceil(N/4) such elements remain,
since y is among the smallest ceil(N/4). After the full minimum pops
there are therefore fewer than N elements below y. Every full maximum
pop is strictly above y, since keys are distinct. So no label at most y
already present could have been accepted there.

At the rejecting batch use the initial segment **through y**. At most
floor(K/4) sample inputs belong to it. At most K full inputs belong to
it, so every one is rejected. Every marked neighbour entered with y,
and was thus either rejected earlier or rejected here. This argument
never requires the algorithm to know the rejecting batch.

Deleting the marks is safe. The exact original optimum remains feasible,
and every competitor in the residual is a competitor in the original.
In particular, there is no assumption that the weight-dependent batching
preserves all feasible sets. In the reversed orientation this same step
fixes original winners. This proves correctness by induction once the
two recursive calls are smaller.

## Accounting

Let s be sample size, r its number of minimum pops, and z the number
marked. There is at most one short arrival group and one short certificate
per batch. Certificates are disjoint even if all representatives hit.

    4s ≤ n + 3h
    4r ≥ d − 3h
    z  ≥ 4r − 3h
    s + (n−z) ≤ 3n/4 + 27h/4 ≤ 7n/8.

Both children are strictly smaller. Comparing every pair in disjoint
local calculations of size at most 2B costs at most Bn, including sorting
the fresh arrivals. This includes the direct base case. By induction the
comparison total is at most Bn + 8B·7n/8 = 8Bn = 7776n. There is no
machine-time bound here. The prototype caches comparisons and may use
substantial uncharged bookkeeping.

## Recovering all three heap outputs

If the final live size is m, complete the tree once with m maximum pops
and once with m minimum pops. The first completion preserves the rejected
set. The second preserves the accepted set. The remaining labels are
exactly the live set. Two calls give [70n comparisons](../../LinearMatroid/TwoExecute.lean)
for the three sets. The earlier decision-tree bound is 15552n. [TwoHeap.linear](../../LinearMatroid/TwoResults.lean)
proves this against an independent sorted-bag reference semantics,
including oversubscribed batches.

## Verification scope

The [direct solver](../../LinearMatroid/TwoExecute.lean) executes the recursive
algorithm and returns the query count. [Two.Direct.flat_oracle](../../LinearMatroid/TwoFlatRun.lean)
proves correctness on flat laminar rules for arbitrary weak orders.
See [the port guide](DIRECT.md) for differences from Python and tests.

The [end-to-end proof](../../FORMAL.md#two-sided-quotas-and-double-ended-heaps)
starts from a list of subsets and lower and upper quotas. It constructs
an input-local comparison tree that works for all assignments of natural
weights. [TwoFamily.linear](../../LinearMatroid/TwoFlat.lean) takes a prescribed
feasible size. [TwoFamily.maximum](../../LinearMatroid/TwoFlat.lean) first
chooses the largest feasible size. Both give the 7776n bound and
simultaneous optimality at every upper weight threshold.

The [whole-tree proof](../../LinearMatroid/TwoBatch.lean) gives
B(h+6) ≤ 18n. The choice B = 972 makes 54h ≤ n, which suffices since
3/4 + 27/(4·54) = 7/8. The Python prototype retains its earlier block
size of 1408 and separate skeleton accounting. Lean implements deletion
on the original heap operations, cancelling a minimum pop along each
removed label's path. The Python prototype recompiles the residual
quota intervals. Both use the original instance for the residual.

The comparison model leaves all other work free. The separate
[RAM evaluator](RAM.md) bounds charges for the direct algorithm.
Python source refinement and compiler costs remain outside the proof.

Run `python3 -B scripts/check_two_sided.py` for brute-force subset comparisons,
full versus batched outputs, certificates, residuals and recursive solves.
Small blocks deliberately stress recursion with a fallback when no
progress is made. The default Python setting B = 1408 disables that fallback.
The prototype uses recursive Python traversal, so very deep inputs may
reach the interpreter's recursion limit.
