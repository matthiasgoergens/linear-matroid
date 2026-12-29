# Charging broken pairs to ranks on a line

[Witnesses on several chains](CHAIN_BARS.md) restore linear loss
when one surviving graph is a matching and cross-component exchanges
at the other basis are certified through a bounded number of sorted lists.

[Crossing rectangles](CROSSING_PAIRS.md) disprove linear robust
matching loss. Removing k labels can destroy Ω(k log k / log log k)
pairs even with two optimal bases and two surviving perfect matchings.

[Two perfect matchings with no common edge](RECTANGLE_PAIRS.md)
lose nearly 5k/2 pairs after removing k labels in binary matroids.
This is sharp for a recursive family of rectangle layouts.

[Routing through promoted pairs](PROMOTION_PATHS.md) forces
path covers on every subset where two surviving matchings disagree,
with simultaneous disjoint routes at each price threshold.

[Short paths can lose a logarithm](LONG_DETOURS.md). With two true
optima on a binary matroid, imposing any fixed path length loses
Ω(k log k) extra pairs after k exceptions, even for a matching
against disjoint paths.

[One basis change restores missing exchanges](PIVOT_CUBE.md).
Worst greedy disagreement bounds the loss in any ordered paired minor
additively. The changed labels route all restored pairs in the original
fundamental graph with explicit restrictions on their positions.

[Shifting the matching](SHIFTED_PAIRS.md) gives linear loss after
deletions in the disjoint-pair case on classes excluding one fan
and one staircase. It also bounds the height of ordered connected
partitions of a fundamental graph.

[Strong components after deletion](SEED_COMPONENTS.md) share a rank
budget of k after k exceptions. Matching loss is linear for bounded
component size and for simple directed cycles of arbitrary length.

[Making the last competitor lose](LATE_SUPPORT.md) bounds every masked
test on arbitrary exchange graphs. When one reversed graph is a
matching, bounded average late competition gives linear matching loss.

[Restoring deleted labels](RESTORE_TEST.md) lets us set matched pairs
aside without a common basis. For two surviving matchings, any large
loss requires many paths through bad pairs alone.

[Changing the common basis](MIXED_TESTS.md) reduces a logarithmic
test-cover lower bound to three tests on a binary family. A general
pivot criterion gives linear matching loss under a path condition.

[Testing two minors at the same basis](TRIANGULAR_TEST.md) gives linear
matching loss in the pair case at bounded average backwards degree.
Two such tests handle a binary family needing arbitrarily many
adjacent-swap orders. Lean verifies the rank bound.

[Adjacent swaps](ADJACENT_BUDGET.md) give O(k) matching loss at
bounded precedence height in the disjoint-pair case. A binary family
with two genuine optima needs arbitrarily many common orders but
only one adjacent-swap test order.

[Broken dots form decreasing subsequences](DOT_LAYERS.md).
Removing Z can disconnect at most λ(Z) pairs from any increasing
sequence of canonical dots across both graphs combined. Lean checks
the rank and connectivity argument.

[A binary interval construction](INTERVAL_FACTOR.md) shows the
logarithm is necessary if one basis is only checked on the paired
edges. The crossing construction above handles two true optima.

Take two arbitrary orders P,Q with greedy bases G,H. Delete k labels Z
from both [reversed exchange graphs](DOT_CELLS.md). Suppose the graph
at **G** now has maximum degree one. There is no degree condition at H.

**Theorem.** Of d = |G−H| disagreements on each side, at least

    d − k − 4k(1 + floor(log₂ k))

can be matched by inversions inside the intersections of the surviving
components, for k positive. For k zero all can be matched. In fact
we use just the surviving reversed exchanges at G. The loss is
independent of the [promotion height](BATCH_CELLS.md), even when it
is linear in d. One can interchange the two orders.

The proof uses one rank budget for the entire line Q. A region of the
line spends its budget on pairs spanning a cut. The two regions left
over **share** the budget when recursing. We obtain a logarithm of the
budget, not a logarithm of the number of labels.

## Isolate the pairs

Contract common winners and delete common losers. The restricted bases
remain optimal and the fundamental graphs are induced. We may therefore
prove the stronger claim using the new, possibly smaller components.
Keep the names G,H for these complementary bases.

By [feasible inversion matching](EXCHANGE_PACKING.md) there is a
perfect matching of reversed G exchanges before deletion. At least
d−k of its edges survive. Keep **all** surviving reversed G edges,
which by hypothesis are disjoint, and put *every* other label aside,
including Z. Denote the pairs by (bᵢ,yᵢ), with bᵢ in G. Let U be their
union and s their count. There are d−s ≤ k labels put aside on each
shore. We have

    bᵢ < yᵢ in P,       yᵢ < bᵢ in Q.

On U use three matroids:

* R is the restriction.
* A fixes the labels put aside according to G, contracting the G
  labels among them and deleting the rest.
* B does the same according to H.

A and B have rank s. For every order on U the R answer contains
both the A and B answers, by diminishing returns. Also
r(R)−s ≤ d−s ≤ k. Throughout, a bad pair means one whose two ends
are in different components of the reversed H graph on U. It
suffices to bound their number.

## A triangular structure at A

In A, yᵢ has bᵢ in its fundamental support at the b basis. For every
other bⱼ in that support we must have

    Q(yⱼ) < Q(bⱼ) < Q(yᵢ) < Q(bᵢ).

Otherwise bⱼ,yᵢ would be another surviving reversed G edge.
Draw j → i for these off-diagonal entries. Arcs go from intervals
strictly to the left to intervals strictly to the right, where
Iᵢ = [Q(yᵢ),Q(bᵢ)].

For any predecessor-closed set of indices, the b labels on it
and the y labels on it are bases of the same flat after taking
closure. Indeed in a topological order one may replace bᵢ by yᵢ
over the previous span. Its other support elements are already
there, and bᵢ is essential. In particular bᵢ is spanned by yᵢ and the y labels of
its strict ancestors, all earlier in Q. Consequently Q greedily
selects all y labels in A. It also selects all of them in B by construction.

We need one further consequence. For any family S whose intervals
contain a common point, contracting all y labels outside S and
restricting to the S pairs in A gives independent parallel pairs.
To see this, first contract all strict ancestors of S using their
y labels. None belongs to S. Now each yᵢ in S is parallel to bᵢ.
The remaining contractions preserve this, and the S y labels
remain independent because the full y set was a basis.

## Marks that work for every local test

Run greedy in Q on R. Mark each winning b. There are exactly
r(R)−s marks since every y wins. For a contiguous interval W in Q
write w(W) for its number of marks. Permute the labels of W arbitrarily,
keeping the rest in Q order. For each of the three matroids the
winners outside W do not change. The number of winners inside W
does not change either, by subtracting the two prefix ranks.

Thus on **every** such test A and B each choose as many labels in W
as there are y labels there. Their union is contained in the R answer.
In particular at most w(W) A winners in W can be absent from B.
The marks are fixed before any tests.

## One cut inside W

Take the bad pairs contained in W whose intervals meet a specified
point of W. Colour the components of the surviving reversed H graph
on U independently red or blue. Keep a pair if its b is red and
its y blue. Write S for the kept family.

Inside W put the unselected y labels first, then both ends of
the S pairs in their relative P order, then all unselected b labels.
It suffices to check wins in A even with all unselected y labels
contracted, and losses in B using only actual predecessors:

* The earlier Q prefix already spans exactly its y labels' closure.
* In A we must check that contracting later y labels does not
  spoil a win proved with them contracted. This is immediate by
  diminishing returns, since an S candidate winning with extra
  contractions wins without them.
* In B the direction is different. Every selected b's fundamental
  support at the y basis precedes it in Q, hence lies before or
  inside W. No later y is needed for the spanning test below.

In A every selected b wins by the parallel-pair observation and the
P order. In B every selected b loses. Indeed each member of its
support is either an unselected y already spanned or a selected y.
In the latter case the colours differ, so the exchange cannot
reverse, and the y precedes the b in P as well. Thus |S| ≤ w(W).
Every bad pair under consideration survives the colouring with
probability 1/4, proving a bound of **4w(W)** on their count.

## Recurse on the marks

An unmarked interval contains no bad pair, by testing a point of
any proposed pair. Otherwise split at a median mark, charging all
pairs containing that point. Each remaining pair lies entirely on
one side. Each child has at most floor(w(W)/2) marks. At each depth
the intervals are disjoint, so the total charge is at most 4w(U).
There are at most 1 + floor(log₂ w(U)) charged depths when w(U)>0.
Adding the d−s discarded pairs proves the theorem.

In the [long chain with a hub](BATCH_CELLS.md#a-long-chain-inside-a-single-strong-component)
the height estimate is vacuous, but the present hypothesis holds with
k = 3. In fact no remaining pair there is bad.

[Lean](../../LinearMatroid/PairBudget.lean) checks the fixed-mark inequality
for every reordering from the rank axioms (`test`), the one-pair
colouring probability (`quarter`) and the recursion bound from the
cut estimates (`budget`). The triangular structure and construction
of the test order are written proofs.

This gives a height-independent example of robust matching on
arbitrary matroids. It leaves two issues for the comparison programme.
The factor log k is too large for a fixed positive fraction of exceptions,
and larger surviving components need not admit the triangular ordering.
