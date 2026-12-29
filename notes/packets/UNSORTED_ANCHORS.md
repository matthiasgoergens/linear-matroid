# Give each element the weight of its latest sampled predecessor

[Aggregating wins across the public tree](../general/GROUP_FUTURE.md) gives
deterministic prediction in O(m H log₂(2HM)) comparisons for m keys of
multiplicity at most M, H = 1 + log* m. This reduces the denominator
in the sufficient batch-gain condition to H log₂(2H) for H = 1 + log* n.

[True-input windows](../boundaries/TRUE_WINDOW.md) replace the worst batch guarantee
by a radius around the actual answer, using kth latest predecessors.

**Update.** [Changing the reference basis](../general/KEY_FLOOD.md) improves
the sufficient batch-gain target to O(n/(H log₂²(2H))) in expectation,
where H = 1 + log* n.

[Grouped prediction](../general/KEY_SEAL.md#6-consequence-for-arbitrary-matroid-preparation)
improves the sufficient batch-gain bound to O(n/(H² log₂(2H))),
H = 1 + log* n. The proxy can itself be predicted.

We can dispense with sorting the anchors in the [witness chain
argument](../boundaries/WITNESS_ANCHORS.md). We need just one route, with the
true order as its starting point. The resulting predictor is itself
a minimum basis computation, on the original matroid with many
copies of a much smaller collection of keys.

Write P for the transitive closure of the comparisons already learned,
n ≥ 1 for the number of elements and

    b(n) = log₂(2 + log₂(n+1)).

Use distinct cheap-first priorities with public tie breaks. The **batch
gain** D is the largest number of new winners in a simultaneous advance
from any extension of P, subject to every subset of the moves giving
an extension. Equivalently use the single scan per extension below.

**New sufficient condition.** If on each minor, on each input, expected
O(n) comparisons suffice to reach expected D = O(n/b(n)), then arbitrary
matroid optimisation takes expected O(n) comparisons. It suffices to
achieve this bound on the VC dimension of the remaining answers or any
of the [cut bounds](../boundaries/CUT_PRICES.md). The earlier criterion required
O(n/log n). This leaves the preparation problem open.

## The predictor

Fix P and the true input a. Sample m labels uniformly without replacement.
Use one sentinel cheaper than all labels. For every y ask for the maximum
weight sampled member of

    {y} ∪ {x | x <ₚ y},

defaulting to the sentinel. Call that key h(y). Assign y this new
priority. Break ties by **one public linear extension d of P**. Run
greedy for these priorities, returning the canonical basis H. The
algorithm never needs the ranks of the keys.

For every integer k ≥ 0 we have

    E |H ∖ G(a)| ≤ k D + n exp(−m(k+1)/n).

The second term may be dropped for k ≥ n. Neither k nor D is an input
to the predictor. For example, conditional on each transcript, one
may take the minimum over k for the analysis.

### Why the rounding works

Give each label x a positive integer position a(x) in the true order.
Use zero for the sentinel. On one padded timeline start at (a(x),d(x))
and aim for (a(h(x)),d(x)), in lexicographic order. No element moves
later. Every sampled element stays fixed. The new positions respect P
because the sets used to define the maxima are nested along P, and d
settles ties. In particular the sentinel group can be arbitrarily large.

Now run the [simultaneous advance recurrence](../batches/BATCH_DISTANCE.md#a-label-can-move-more-than-once)
for k steps in the proof only. Each step gains at most D winners.
The only remaining elements that can gain when going straight to the
target are those not yet there. By [the endpoint lemma](../boundaries/WITNESS_ANCHORS.md#stop-the-paths-early),
each such y ends a chain of k+1 in a suffix of the input containing
no sampled weak predecessor of y. For each y with a chain that long,
fix before sampling a chain with latest possible start. All its k+1
labels must have missed the sample. This has probability at most
exp(−m(k+1)/n). Sum over y. The number of gains bounds the number
of missing winners since the answers have the same size.

This argument only charges for advancing to the rounded order. There
is no need to minimise a score over possible reference orders.

### How to solve with unsorted keys

Learn the n maxima together by [set maxima](../../THEORY.md#verification-and-sampling).
For m positive this costs expected O(m log₂(2+n/m)) comparisons.
The occurrence groups are now known. Conditional on this computation
and the sample, start a fresh [joint forest](../batches/JOINT_FOREST.md) solve
on the m+1 keys with submodular function

    f(A) = rank({y | h(y) belongs to A}).

Disjoint groups commute with union and intersection under inverse image,
so f is submodular. Its greedy increments are the counts of H in the
groups. Each vector has a unary description of length at most n+m+1.
[Count decoding](../repair/COUNT_REPAIR.md#from-counts-to-answers) recovers H
without further comparisons. Among bases with the prescribed counts,
minimise the sum of the public tie indices d. The key part of the
cost is common, and greedy with distinct padded priorities is unique.
Comparisons with the sentinel are free.

The resulting bound is O(n + (m+1)b(m+1)) expected comparisons on
every fixed order. The polynomial or exponential cost of structural
search is outside this model. We use the existing written joint
forest bound, which is only partially formalised.

### Exact optimisation

Suppose E D ≤ Cn/b(n) for a constant C ≥ 1 after preparation.
Choose k = ⌊b(n)/(50C)⌋, m = min(n,⌈4n/(k+1)⌉). Then m b(n) = O(Cn).
If m = n the predictor is exact. Otherwise the mean misses are at most

    (1/50 + exp(−4))n < n/24.

Thus [fresh prediction and repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
finishes in expected linear comparisons. All preparation is repeated
independently in each call, conditional on its input.

## The exact worst batch from a fixed order

There is a useful simplification for studying D. Given an extension u,
run greedy to get G. **Keep G in place. Move every loser to immediately
after its last P-predecessor in the original u**, or to the very start
if there is none. Use spare slots before the next old label, with any
consistent ordering within a gap. Denote the resulting extension by v.

Every subset of these moves is legal. Even if a predecessor stays
put its successor remains after it. To see optimality take any other
batch from u. Undo the advances of old winners, retaining its moves
on old losers. Every newly won label still wins because it has only
lost competitors. Now move all old losers to their earliest permitted
gaps. Every old winner sees a superset of its competitors, so the
number of surviving old winners cannot increase. Hence v maximises
new winners. In particular D can be computed with just two greedy
scans per extension, with no enumeration of pairs of extensions.

This gives a more local preparation target. For any extension u, an
old loser y has no chance to gain in v if its last known predecessor
in u is at or beyond its last fundamental circuit partner in G. Even
when many losers can gain separately, counting their **simultaneous**
successes is enough.

[The batch graph](../batches/BATCH_GRAPH.md) settles the question of equality
with VC dimension. The Fano matroid gives a strict gap. A counting
argument shows that the two parameters are sublinear together.

## Verification

[UnsortedAnchors.lean](../../LinearMatroid/UnsortedAnchors.lean) proves the
maximum specification, monotonicity, fixed sampled labels, tie handling
and the deterministic error inequality kD plus the charged endpoint
count. [BatchMaximum.lean](../../LinearMatroid/BatchMaximum.lean) proves the
maximality inequality given the earliest order's predecessor property.
The construction of spare slots, sampling average and comparison cost
are written proofs.

[scripts/check_unsorted_anchors.py](../../scripts/check_unsorted_anchors.py) checks 64
five-element binary examples. It enumerates every starting order and
every reachable endpoint order, every sample, every k from 0 to n,
and all bases for the count decoder. For the reachability test, a
new order must put each y after all labels through its last old
predecessor. Conversely place each new label, in new order, just
after the latest old predecessor required so far. The stated test
ensures that predecessor is strictly before the label's old position,
so the placements form one legal batch.
