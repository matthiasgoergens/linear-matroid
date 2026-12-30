# A single augmentation merges a one-unit improvement in parallel

[Sharing path shortcuts](PATH_SHORTCUTS.md) minimises the common set of enabled swaps in linear comparisons even when learning the separate costs would require sorting.

[Correcting a whole menu](EXCHANGE_SCREEN.md) gives an exact rank test for freezing every label untouched by a failed prediction.

Take two bases D (incumbent) and C (proposal). The prices are strict,
cheaper first, with a public partial order P. Fix a tolerance t ≥ 0.
Suppose on every ideal I of P,

    C(I) − D(I) ≤ t+1,

where C(I) counts members in I. We want a basis that keeps at least
D(I) and reaches at least C(I)−t on each ideal still possible after
our comparisons. This is exactly the situation in a
[walk](MERGE_WALK.md) with one exchange per proposal and fixed t.

**Theorem.** One shortest augmenting path suffices. All comparisons
are disjoint and can be made in parallel. The pairs can be found
using a public comparison graph and the single-element exchange tests
at D. The algorithm works directly in the given matroid. With
[virtual bases](VIRTUAL_MERGE.md), it achieves exactly the virtual
preparation distance and gives an elementary proof of optimality for
that distance in the one-unit case.

## The algorithm

Make a bipartite graph with left side C−D and right side D−C, each
of size s. For x on the left and y on the right give xy cost

* zero if y is publicly known cheaper than x,
* one otherwise if D−y+x is a basis,
* infinity otherwise (omit the edge).

Zero edges need not be exchanges. A unit edge may already be known
in the opposite direction, in which case we need no new comparison
for it. Costs count prospective pairs.

Take any maximum zero-edge matching. If its size is at least s−t,
return D. Otherwise it has size s−t−1. Find a simple augmenting path
minimising the number of forward unit edges. A standard shortest path
search suffices, traversing unmatched edges left to right and matched
edges backwards. Augment the matching. Compare the endpoints of every
unit edge on the path and replace y by x precisely when x is cheaper.

## Why this works

By Hall's theorem the free matching shortfall is the maximum of
C(I)−D(I) over ideals. Indeed for any left subset take its downward
closure, which includes exactly its free neighbourhood on the right.
Conversely for any ideal its left members have all their free
neighbours inside it. A perfect matching exists in the full graph.
For left subset X, its exchange neighbours together with C ∩ D span
X by the fundamental circuits. Independence of C gives at least |X|
neighbours. Thus an augmenting path exists whenever needed.

List the unit edges (xᵢ,yᵢ) in path order. For i < j **there is no
edge from xᵢ to yⱼ**. Such an edge would shortcut a subpath paying
at least two units by paying at most one. In particular xᵢ belongs
to the hyperplane spanned by D−yⱼ, whereas xⱼ does not.

Consequently **any subset** of the indicated swaps is feasible.
Start with the untouched D labels outside the pairs and add the
chosen endpoint of each pair in path order. All earlier additions
are in the hyperplane missing the current row, and either choice
for the current pair raises rank. The final set is a basis.

Every swap improves the price, so the result dominates D. In the
augmented matching each matched x is represented by a distinct
selected element no dearer than x, either a free neighbour or the
cheaper endpoint of a unit pair. Common labels represent themselves.
At most t tickets are unmatched. The result therefore dominates C
up to t on every remaining ideal. Each swap moves both bits toward C,
so the [linear movement bound](MERGE_WALK.md) applies unchanged.

## Exact distance in the virtual case

Use the ideal extension J as the matroid in the algorithm. Let k be
the number of unit pairs on the shortest path. Taking **all** of the
challengers in those pairs, regardless of price, gives a virtual
basis at distance k from D dominating C up to t on the old ideals.
Thus the preparation distance L is at most k.

For the converse take a closest feasible virtual E, breaking ties
toward C. The [nearest tie lemma](MERGE_WALK.md#choose-the-nearest-tie)
gives D ∩ C ⊆ E ⊆ D ∪ C. Free edges match all but at most t of C−E
to E−C by the same Hall argument. Match E−D to D−E by exchanges at D.
The two matchings have disjoint endpoints and give at least s−t edges
at cost at most L. In the symmetric difference with the initial free
matching there must be an augmenting path, and it costs at most L.
This proves k = L. It concerns the preparation distance, not a lower
bound on all algorithms. In the original matroid the nearest tie
argument need not apply, but feasibility and the single batch do.

## Two ways to reuse the work

In the virtual version every comparison won by the incumbent leaves
the collection of D-tight ideals unchanged when D stays fixed.
Indeed D−y+x feasible implies that every D-tight ideal containing x
already contains y. Adding y < x therefore discards no tight ideal.
The single-exchange graph at D in the updated ideal extension is
unchanged, since a move is blocked precisely by a tight ideal.
Only the free comparisons need updating until a replacement occurs.

For fixed proposals we may simulate a whole run of confirmations,
even though later paths depend on the new free edges. Finding its
[first failure](../batches/FIRST_ERRORS.md) costs expected linear
comparisons and identifies the first changing batch. A bound on
the cost across many such restarts is still needed.

[AugmentMerge.lean](../../LinearMatroid/AugmentMerge.lean) proves
simultaneous feasibility for arbitrary endpoint choices from the
triangular hyperplane witnesses, and the shortcut arithmetic. The
matching and distance arguments are written proofs.
[Exhaustive enumeration](../../scripts/check_augment_merge.py)
on four labels checked all 20,527 initial maximum free matchings
in 19,853 one-unit virtual instances. All 24,318 minimum paths and
49,008 subsets passed the distance, triangularity, feasibility and
domination checks.
