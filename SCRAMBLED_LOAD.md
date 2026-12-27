# Absolute prices can pass the load test on an easy connected matroid

The [local load theorem](LOCAL_LOAD.md) allows arbitrary overlapping
public groups. Even just a partition can matter.

Let m tend to infinity and k tend to infinity with k = o(log m).
Take m public blocks of 2k labels each. A set is independent if
it has at most k members per block and at most mk−1 altogether.
This is the truncation by one of the direct sum of uniform matroids.
It is connected. Two labels in one block lie in a common (k+1)-circuit,
and two from distinct blocks can be included in a transversal taking
k per block, which is a circuit by the last quota.

On **every order**, keep the cheapest k in each block and drop the
most expensive survivor. This is greedy, and deterministic linear
selection and a maximum scan take O(n) comparisons, n = 2km.

## Separation at the empty comparison transcript

Fix d ≥ 1, 0 < δ < 1 and η > 0. Consider any exp(O(n)) menu of
global dictionaries satisfying (1) of LOCAL_LOAD. The codebooks
may be tailored to this matroid and the following law. Fix each
internal block order. Keep the last block fixed and uniformly
permute the other m−1 blocks, keeping each consecutive. Then
with probability tending to one, **every** dictionary admits a
selection F of at most dn exchanges with degree at least d on
(1−δ)n labels and load below η c_R on every valid offer.
Each dictionary can have its own selection. This includes the
original polynomial rectangle test, using cost O(log n) including
the index and gap and adjusting η by the constant.

In contrast, take the m blocks and the whole ground set as public
groups. For **every order**, even outside this law, some entry of
one menu precludes the selection. Name the optimum and the rank
of its last winner in the entry (at most n·2^n choices). In each
block use its number of winners as a local gap price. All winners
in it precede all losers there by the exchange criterion. Any
cross-block exchange brings a loser into the basis from a block
below capacity. That loser could replace *any* winner, so the
last winner's rank is a global price for all such exchanges.

Give each block one offer for its internal exchanges and use one
global offer for the crossings. Give each cost one. Now |F| must
be below η(m+1), whereas the degree requirement needs at least
(1−δ)nd/2 edges. Condition (1) holds with room to spare. Even on
arbitrary truncations of partition matroids and their minors the
same price construction works: adjust block capacities and total
rank for an independent contraction and clip them after deletion.
For small blocks simply use η < 1, forcing F empty. Rank zero
needs no price.

## Why the global test fails

Take H to consist only of the internal exchanges off the last
block. In each such block each of its k winners can be exchanged
for any of its k losers, so H is
a disjoint union of complete bipartite graphs plus 2k isolates.

Suppose an entry precludes F. Use the ticket maximiser of
LOCAL_LOAD **without making any comparisons**. Its selected set
has more than δn vertices of degree below d. Some fixed positive
fraction of the blocks must contain a deficient vertex. More
precisely at least δm−1 nonfinal blocks do. Choose one deficient
vertex in each such block. It has an unselected incident edge
once k ≥ d. Those edges form a matching satisfying the insertion
inequality. The short cover therefore gives a subset costing O(n)
that hits at least (δm−1)/2 distinct nonfinal blocks.

For any single subset of valid global offers, each nonfinal block
with a claimed internal exchange has its **exact position** revealed.
Indeed the offered winner price lies between the endpoint ranks,
weakly at the low end and strictly at the high end. Both ranks
belong to the same interval of 2k consecutive positions. The
price therefore determines the block index by rounding. All
claimed pairs and prices are fixed by the subset and entry, even
when validity depends on the order. Inconsistent subsets never
succeed.

For t = floor(δm/4) and large m the chance a fixed such description
gets all the required positions right is at most

    1 / ((m−1)(m−2)⋯(m−t)) ≤ (2/m)^t.

There are only exp(O(n)) affordable subsets over all entries by
the product bound. Since n = o(m log m), the union probability
vanishes. The proof even allows tailoring the menu to the full
optimum, which is constant in this experiment.

This obstruction concerns a single application of global prices
before any comparisons. It puts no restriction on learning the
internal comparisons directly or preparing a better transcript.
