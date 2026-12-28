# Prefix medians from lazy insertion buffers

Matthias suggested using a buffered treap for the [running median of
a random permutation](https://cstheory.stackexchange.com/questions/55257/running-median-of-random-input-sequence-in-linear-time).
Here is a comparison bound for a version with permanent pivots.
The proof uses neither a known final length nor independence of the
orders of successive prefixes. We do not claim priority.

**Theorem.** On a uniformly ordered stream, reporting the lower median
after each of n insertions uses O(n) expected key comparisons. The same
conclusion holds for any fixed interior quantile, or a fixed number of
such quantiles. The order of every finite prefix must be uniform.
All keys are distinct, with any tie-breaking included in that premise.

## Algorithm

Append an item to the root buffer. To select a rank, start at the root.
At each visited node choose a pivot if it has none. Keep that pivot
forever. Send each other pending item left or right by one comparison
with the pivot, append it to the appropriate child buffer and clear the
current buffer. Subtree counts include unresolved items. They tell us
which child to visit, or whether the pivot answers the query. Leave the
other child alone. Each item crosses any one pivot at most once.

Take the oldest pending label as pivot for now. By stable partition,
the pivot at an interval is the first arrival in that interval, even if
the node was opened much later. Thus this is the usual insertion-order
binary search tree with most of its comparisons postponed.

## The event that pays for a comparison

Use independent uniform real keys X₁, X₂, … on [0,1] for the proof.
This gives the same order distribution for every finite run.
For j < i, let Gⱼ be the open gap around Xⱼ among the first j−1
keys, using 0 and 1 as sentinels. Write Wⱼ for its length.

If Xᵢ is ever compared with Xⱼ, then

1. Xᵢ lies in Gⱼ, and
2. a prefix median at some time t ≥ i lies in Gⱼ.

Indeed, Gⱼ is precisely the subtree interval of Xⱼ in the ordinary
insertion tree. The algorithm visits that node only to answer a rank
query in its interval. This remains true if the comparison is delayed
for a million insertions.

Fix j and take ε = j^(−1/4). Let I be the band of radius ε around
1/2, clipped to [0,1]. If Gⱼ misses I, the second event requires a
median outside I at some time t ≥ j. For a given t the number of keys
below a band edge is binomial. Hoeffding's inequality on each side
bounds this exceptional probability over all such times by

    ∑_{t≥j} 2 exp(−2t ε²) = O(√j exp(−2√j)).

This is summable in j. No independence between times is needed.

If Gⱼ meets I, the first event has probability, jointly with that
intersection,

    E[Wⱼ 1{Gⱼ meets I}] ≤ √( E[Wⱼ²] Pr[Gⱼ meets I] ).

Here we used independence of Xᵢ from the first j keys, never from the
future medians. Two elementary spacing estimates finish the proof.

* E[Wⱼ²] = 6/((j+1)(j+2)). Two extra independent points must both
  land in the gap. Equivalently they and Xⱼ occupy three consecutive
  ranks among j+2 points, with probability j / binom(j+2,3).
* Pr[Gⱼ meets I] ≤ 2ε + 2/j. Either Xⱼ lies inside I or it is the
  nearest of the first j keys outside one of its two ends on that side.
  Each such neighbour has probability at most 1/j of being Xⱼ.

Consequently the comparison probability is O(j^(−9/8)) plus a
summable tail. For **each individual arrival i**, summing over j < i
gives a constant expected number of comparisons against older pivots
over its **entire future**. Summing over i proves the theorem. The same
argument centres the band at any fixed quantile for rank ceil(qt).
A union bound handles any fixed finite collection.

## Randomised priorities

The same comparison-count distribution holds if each node chooses
the pending item of lowest independent priority when first opened.
In fact fix any priority vector independent of the keys, breaking
ties by arrival index. Conditional on the routing history and the
unordered key set in an unopened buffer, the assignment of those
keys to its labels is exchangeable. Every item has passed only tests
against ancestors. Swapping two keys in that buffer changes no such
test, no earlier subtree count and no earlier rank-query path. So the
chosen label has a uniform key in that set. After partition the same
symmetry holds separately in both children. Induction gives the same
law of buffer sizes, pivot values and comparison counts as FIFO.
This argument is for prescribed rank queries. A new arrival with
better priority never rotates above an existing pivot. The proof
does not cover that fully dynamic treap variant.

## Worst-case safeguard and cost model

Ascending input makes the unguarded FIFO version quadratic. For an
unknown horizon, use doubling epochs [m,2m) for m = 1,2,4,… . Start
an epoch with all previous items in one untouched FIFO buffer in
arrival order. Stop lazy processing if it would exceed
m ceil(log₂(2m)) comparisons in the epoch. On that event sort the
current prefix and finish the epoch with a balanced rank tree,
including the triggering query. Restart unconditionally next epoch.

This costs O(m log(2m)) in the worst case per epoch. The unguarded
epoch costs O(m) comparisons in expectation by the proof above,
which allows skipping earlier queries. Markov bounds the fallback
probability by O(1/log(2m)). Its expected cost is therefore O(m).
The epoch sums give O(n log(2n)) worst case and O(n) expected on
uniform orders. This wrapper is optional and is not in the prototype.

A search can walk past many already empty buffers. The theorem counts
key comparisons, not pointer traversals. It makes no claim about the
two-pairing-heap method. [scripts/prefix_medians.py](../../scripts/prefix_medians.py) checks
both frozen-pivot rules on all permutations through n = 8 and compares
their joint histograms of comparisons and visits. Run
`python3 -B scripts/prefix_medians.py`. The proof here is written mathematics.

## Connection to matroid queries

The prefix median is the boundary of a uniform-matroid optimum of
changing rank. The transferable argument is a bound on how often an
old pivot interval can be needed. For example the proof still works
if, except with probability summable in j, *every* future requested
key from time j onward lies in a fixed union of O(1) bands of total
width O(j^(−δ)) for some δ > 0. The same spacing argument then gives
a summable O(j^(−1−min(δ,1)/2)) term.

In the [static matroid algorithm](../pivots/LAZY_PIVOTS.md) the stopping test
is instead whether a label is forced. There can be many separated
exchange thresholds. Uniform arrival order does not force them into
a common median band, nor does it randomise a fixed assignment of
weights to matroid labels. The useful question is whether a particular
problem admits a few concentrated boundaries per independent buffer.
