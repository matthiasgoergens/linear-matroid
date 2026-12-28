# Reciprocal exchanges control median selection

[Delaying packs and replaying exchanges](DELAY_PACKS.md) gives
deterministic O(n log₂(k+2)) comparisons when each layout edge
separates at most k pairs of any ordered paired minor. This includes
bounded split width and allows unbounded ordinary connectivity.

**Update.** [The two-pattern theorem](PAIR_STAIR.md) characterises
bounded paired size on minor-closed classes without any field assumption.

Fix a strict increasing order and let G be the optimum. Draw an edge
from winner x to loser b when G−x+b is a basis. All edges go forward.
Associate to each edge the closed interval from x to b in this order.
Write

* w for the maximum number of pairwise disjoint edge intervals,
* m for the number of reciprocal edges, where b is the cheapest
  neighbour of x and x the most expensive neighbour of b.

**Theorem.** Deterministic median recursion uses O(n log₂(1+w))
comparisons, and w ≤ m. If w = 0 it uses zero comparisons. Neither
parameter, the edges nor G are given to the algorithm.

Every edge interval contains a reciprocal edge interval. Replace
either endpoint by the other endpoint's preferred neighbour whenever
this changes the edge. The interval strictly shrinks. Thus w is
unchanged if only reciprocal intervals are used. Equivalently w counts
the minimum number of gaps between consecutive labels needed to cut
every exchange interval, by choosing the last gap of the earliest
ending remaining interval and repeating. Here disjoint gap sets and
disjoint closed intervals agree, since no label is both winner and loser.

## The algorithm

For each consecutive range solve the restriction to that range after
contracting all cheaper labels. If the minor has only one basis, return
it for free. Otherwise select and partition at its median, solve the
two strict subranges and decide the pivot by the rank jump over its
predecessors. This is ordinary greedy by ranges. Keep the entire
range until splitting, even if some of its labels are already fixed.

The basis of the range is G intersected with it. The earlier winners
span the cheaper labels, so a single exchange in this minor also works
in G. Indeed the changed prefix basis spans the same prefix as before,
and the later basis extension still works. Conversely any exchange
inside the range working in G is independent over the earlier winners
and works locally. Hence the ranges needing comparisons are exactly
those containing an entire exchange interval. A basis in a matroid
with another basis always admits an exchange by basis exchange.

At depth i the ranges are disjoint and of size at most n/2^i. At most
w need comparisons. For w positive put k = ceil(log₂ w). The first
k levels cost at most kn in units of the linear median routine. All
remaining levels together cost at most 2wn/2^k ≤ 2n. This proves the
bound. It can be useful even when the answer itself is large, as in a
balanced uniform matroid where w = m = 1.

## Exactly which minor controls the worst order?

Call a minor paired of size s if its ground set partitions into two
bases x₁,…,xₛ and b₁,…,bₛ whose corresponding prefixes span the
same flat at every index. This is the [unique perfect matching
condition](../projections/MATCHED_CUT.md). Let P be the largest such s, allowing zero.

    max over orders w = max over orders m = P.

For an order with m reciprocal pairs, contract the winners not paired
and delete the losers not paired. This preserves exactly the exchanges
between the remaining sides. Index the pairs by increasing winner
weight. Every neighbour of bᵢ other than xᵢ is an earlier x, by
reciprocity. Thus bᵢ lies in the span of x₁,…,xᵢ and outside the span
of x₁,…,xᵢ₋₁. Induction gives equal prefix spans and proves m ≤ P.
This also explains the triangular structure of [batch swaps](../certificates/MUTUAL_BATCH.md).

Conversely present all contracted labels first, the minor labels as
x₁,b₁,x₂,b₂,…,xₛ,bₛ next and all deleted labels last. The order within
each outer part can be arbitrary. Greedy in the middle chooses the x's.
Each paired swap works there by the prefix flats and lifts through
the later extension. Their intervals are disjoint, giving w ≥ s.

Consequently excluding a fixed paired size gives a minor-closed,
dual-closed class with a deterministic linear comparison bound.
For duality use the complementary basis, transpose its exchange
graph and reverse the triangular ordering. The property of having no
paired minor above the threshold then passes to the dual since duality
interchanges contraction and deletion. This does not settle the
general problem. Even parallel pairs give P = n/2 and admit a direct
linear algorithm. A large paired minor alone gives no promise on
how its pairs interleave in the actual order.

[ReciprocalWidth.lean](../../LinearMatroid/ReciprocalWidth.lean) proves
the interval descent and geometric tail bound. The minor arguments
and median recursion above are written proofs.
