# What surviving nominations tell us for free

[Disjoint projection paths](PROJECTION_ROUTES.md) bound membership errors by a separator in the hidden graph of changes and the number of true changes that overflow the two-contact screen.

Fix a reference basis and a strict order, minimising. Can we keep the
[reciprocal pivot](RANK_PROFILE.md) cache without a degree bound?
Yes. The catch is the difference between learning membership and
learning partners. Even on binary matroids, having only a vanishing
fraction of memberships left to decide can coexist with a sorting
lower bound for the partners.

## A cache with no promises

On the current exchange graph every row points to the cheapest of
itself and its neighbours, every column to the dearest. A self choice
has no improving edge, so nobody else points to it. Retire such
labels by contracting rows and deleting columns. This leaves the
other adjacencies unchanged. Write f for the resulting pointers.
Every target is a certified change by the circuit and cocircuit rules.

In each round pivot all reciprocal pairs, contracting their columns
and deleting their rows. This reports exactly the improving dots of
the [rectangular rank profile](RANK_PROFILE.md) over all rounds.

**Keep every pointer whose target survives.** Indeed let row u point
to v and pivot row x with column y different from v. If u did not
touch y then no surviving adjacency of u changes. Otherwise v is
strictly cheaper than y. Every adjacency that changes at u has its
column adjacent to x before the pivot, by the
[rank-two rule](CHANGED_PIVOTS.md#why-the-degree-two-bound-survives).
Such columns cost at least as much as y. Hence v stays adjacent and
best. Reverse the order and transpose for columns. This proves batch
persistence as well, since the other reciprocal pairs keep both
pointers through each individual pivot.

Before the pivot batch let L be the number of leaves (indegree zero)
and q the number of surviving labels pointing into the batch. These
are the only q labels needing new queries. Then

* q ≤ L, and the next leaf count cannot increase.
* The refresh takes at most q L comparisons, regardless of degree.

To see this, give each vertex a score, larger for dearer rows and
cheaper columns. Along two pointers the score strictly increases
unless we return to the same label, since the original label was
eligible for the second choice. Thus every path ends in a reciprocal
pair. Each vertex outside the pairs lies on a path from a leaf,
by walking backwards. Each such path contains at most one label
needing a refresh, the last one before the pair. A surviving vertex
with an incoming pointer keeps it, since removed vertices pointed
to each other and surviving pointers persist. A fresh self choice
cannot have an incoming pointer from another vertex.

Walk from every leaf, stopping before the pair, skipping previously
covered tails. This partitions survivors into at most L paths. Each
path is **already sorted separately on each shore** by the two-step
inequalities. For each fresh query, use the new unweighted graph to
take just the best eligible label per path, then compare these
against the query label. This includes the possibility of a new
self choice. No comparison is charged for locating an eligible
position in a known list.

With mᵢ labels before round i this gives expected cost

    O(n + Σᵢ min(mᵢ, qᵢ Lᵢ))

by using [shared extrema](../../THEORY.md#verification-and-sampling)
for the first pointers and whenever a complete refresh is cheaper.
The cache option itself is deterministic. We can also stop after
any batch and merge the lists on each shore, then merge the shores,
and compute all remaining dots for free. In particular the initial
leaf count L gives expected O(n log(2+L)) for the whole matching.
If the paths have lengths sⱼ we can replace the merge term by
Σⱼ sⱼ ceil(log₂(n/sⱼ)) plus O(n), using a binary merge tree with
these depth bounds by Kraft's inequality.

**For the basis alone** even that merge is unnecessary. Immediately
after the first nominations, contract all certified winners and
delete all certified losers, forgetting the reference. Only L labels
remain. Sorting them suffices, or use the
[general algorithm](../general/FUTURE_TREES.md) on L. This observation
also applies at any later stopping time using the current leaf count.

## A sharp separation on binary matroids

For d layers of width w, take one anchor row and column at level 0,
then w rows and w columns per level 1 through d. Thus n = 2+2dw.
Represent the matroid by [I | A] over the two-element field. Use the
identity as reference. A is block tridiagonal.

* The anchor entry is 1. Both blocks between 0 and 1 are all ones.
* Both blocks between consecutive positive levels are identities.
* Choose the diagonal blocks to give the same invertible w by w
  matrix D at each positive level **after eliminating earlier levels**.
  This is always possible. In eliminating a leading block P with
  off-diagonal blocks R and S, only the next diagonal block changes,
  by adding S P⁻¹ R. Set that block initially to D plus this correction.

All columns are cheaper than every row. Columns run from cheap to
dear by level and then index. Rows run from dear to cheap by level,
with an arbitrary permutation inside each positive level.

The initial nominations are independent of these permutations.
Each label outside the anchor points one level back, switching
shores and retaining its index when possible. The anchor is reciprocal.
Thus L = 2w. In fact A is invertible so all columns win, whatever
the permutations. Even a solver without the order promise can test
this sufficient condition in linear comparisons.

But the improving matching splits into d separate rank profiles of
D with rows permuted. Indeed rectangle ranks here are ordinary
submatrix ranks by quotienting out the retained unit rows. Every
square prefix ending at a level boundary has full rank, so no dot
crosses that boundary. Inside a level the contribution beyond the
earlier full square is exactly the corresponding prefix rank of D
by block elimination.

### One fixed binary block carries factorially many answers

Take D uniform invertible and independently permute the rows uniformly.
For any t the leading t by t square has expected nullity at most one.
Indeed each nonzero combination of its first t full rows is uniform
nonzero in w coordinates. The chance its first t coordinates vanish is
(2^(w−t)−1)/(2^w−1). Even after multiplying by 2^t−1 this is at most
one, and the number of nonzero kernel vectors dominates nullity.

Fix a D for which the mean sum of these nullities over permutations
is at most w. At least half of row permutations have sum at most 2w.
For each such permutation write pᵢ for the position of the row paired
to column i. Nullity at t counts i ≤ t with pᵢ > t. Hence

    Σᵢ |pᵢ−i| = 2 Σₜ nullity(t) ≤ 4w.

There are at most 2^w binom(5w,w) such position vectors, by signs
and stars and bars. Given the **labelled** matching and the position
vector one recovers the entire row permutation. So this fixed D has
at least w! / 2^O(w) distinct labelled matchings.

Taking products across levels gives Ω(dw log w) comparisons for
unbounded w, even in worst-input expectation for exact randomised
algorithms (use a uniform distribution on distinct outputs and the
binary decision tree bound). Taking d = w makes L only Θ(√n) and
still forces Ω(n log n) comparisons for the matching. Thus even
perfect reuse of surviving nominations cannot justify computing
every improving dot on the way to a linear basis algorithm.

[NominationChains.lean](../../LinearMatroid/NominationChains.lean)
checks the single-pointer update given the adjacency rule, path
coverage, two-step ordering and uniqueness of a refresh along a path.
The cost analysis and binary lower bound are mathematical proofs here.
