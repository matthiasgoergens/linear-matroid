# Leave two improving exchanges per outsider

[Exempting safe columns](STAR_ODDS.md) reduces the symmetric deletion factor to 1.455 for column degree two.

[Choosing a reference basis](CAPACITY_MENU.md) from exp(O(n/log n))
candidates costs expected linear comparisons. We pay for each outsider
with more than two improving exchanges at the best basis, plus εn.

[Deletion to a sparse graph class](SPARSE_DELETION.md) gives
a+b+√(ab)+εn expected deletions when a rows and b columns suffice.
It allows different components to use different solvers.

A [cover of improving exchanges](PIVOT_DESCENT.md) removes every
improving edge. We can leave enough edges for a perfect matching
and still make progress. The reason is that a matroid problem in
which every outsider has at most two improving exchanges against a
specified basis admits a linear-comparison solution by
[two minimum spanning forests](../graphic/PREDECESSOR_FOREST.md).

Here we **find** a deletion that makes this happen, even though the
improving graph is hidden. The two ingredients are a pivot scan on
a random thinning of the proposals and an exact inspection of the
sparse remainder. The scan need never name the pivot of each victim.

## The graph problem

A public bipartite graph on n labels proposes that a row is cheaper
than a column. Its edge is active if the column is actually cheaper.
Use a strict order throughout. For any fixed ε > 0 we can remove
vertices so every remaining column has active degree at most two.
The output is always feasible. For every fixed order,

    E number removed ≤ min (3a + b) + εn,                       (1)

where the minimum ranges over all feasible removals of a rows and
b columns. The expected comparison cost is O_ε(n). Graph computations
and enumeration of unweighted choices are free.

We can view the constraints as stars consisting of three distinct
neighbouring rows and their common column. Every active star needs
a removed vertex. A direct scan of all stars could be expensive.
Treating them as individual edges throughout would also charge for
the two edges the benchmark is allowed to leave at each column.

## Algorithm

Let d ≥ 2 be an integer with 6/d ≤ ε. Write τ = 1/d, p = 1/(8d²),
η = 1/(4d³). Give each vertex a price z in [0,1], initially zero,
and a coefficient w equal to three for rows and one for columns.
Repeat the following d⁴ times, using independent coins each time.

1. Keep only proposals whose two prices sum to less than 1−τ.
   Thin these proposals independently at rate p. Run the
   [random pivot scan](PIVOT_COVER.md) on the thinning. Let V be
   its victims, a cover of all thinned active edges.
2. On vertices outside V recover **all** active edges among the
   proposals kept before thinning. Find any maximal collection of
   vertex-disjoint active stars on these edges whose four prices
   sum to less than 1−τ. Add all their vertices to V to obtain U.
3. Save a feasible deletion. Remove U, then choose a threshold
   s in (0,1−τ). Remove a row when 3z ≥ s and a column when
   z > 1−τ−s. Use the cheapest rounding over that interval.
4. Update each price to the projection onto [0,1] of

       z − η (w − 4d · 1[vertex in U]).

Return the smallest saved deletion. All prices are rational.
Testing one interior threshold per interval between breakpoints
suffices for the averaging bound.

A surviving active star would have three row prices below s/3
and column price at most 1−τ−s. Its total would be below 1−τ.
Each of its edges would therefore have been kept in step 1, and
the star contradicts maximality in step 2. For uniform s the extra
removal probability at a vertex is at most wz+τ. Indeed multiplying
the probability by 1−τ gives at most wz. The saved cost c satisfies

    c ≤ w·z + τn + |U|.                                        (2)

## Why we can afford the exact inspection

Condition on the past. For any fixed set V missing l kept active
edges, the chance of covering the thinning is at most exp(−pl).
Union bound over the 2^n vertex sets. Even for the scan's chosen V,
the expected number of missed edges is at most (n ln 2 + 1)/p,
by integrating the tail bound capped at one. Ask for all remaining
directions with the original guesses via
[graph correction](../batches/BUCKET_GRAPH.md). This costs expected
O(n log(2+1/p)) comparisons by concavity, including the allowance
for exceptionally bad thinnings. No success test is needed.
Thus the whole search costs expected O(d⁴ n log(2+d)) comparisons.

## Why the updates work

Fix any feasible deletion vector b with entries zero or one. In this
section b denotes the vector, so w·b is the benchmark cost in (1).
For a set U let D(U) be the sum of b−z on U. We claim, conditionally
on all previous rounds,

    E |U| ≤ 4d E D(U) + τn.                                    (3)

First fix the thinning. Give each thinned active edge e mass fₑ
equal to the probability its row takes its column in the pivot scan.
By interchanging the two positions this also equals the reverse
probability. The masses incident to each vertex therefore sum to its
probability of being a victim. For e write x for its price sum,
y for its benchmark sum and j for the indicator y = 0. Then

    2τ fₑ ≤ 4 fₑ (y−x) + 4 fₑ j

since x < 1−τ and y+j ≥ 1. Sum over edges. The left side gives
τ E|V|, the first term on the right gives 4 E D(V). The last
term costs at most 4 per thinned edge left by the benchmark.
Over the thinning there are at most 2pn such edges in expectation,
since the benchmark leaves at most two per surviving column.

Each disjoint star added in step 2 has benchmark sum at least one
and price sum less than 1−τ. Its four vertices therefore contribute
more than τ to D(U). Adding the two charges gives

    τ E|U| ≤ 4 E D(U) + 8pn.

This is (3). The distinction between charging sampled edges and
charging actual stars is essential. No direction or edge probability
needs to be computed by the algorithm beyond the specified tests.

Write h = w − 4d 1_U. By (2) and (3),

    E(c − w·b) ≤ E[h·(z−b)] + 2τn.

Projection cannot increase distance to b. With Φ = ‖z−b‖² and
primes for the next prices,

    Φ' + 2η h·(z−b) ≤ Φ + η² ‖h‖² ≤ Φ + 16η² d² n.

Hence d E(c − w·b) ≤ 2d⁴ E(Φ−Φ') + 4n. Sum over d⁴ rounds,
use Φ initially at most n and finally nonnegative, and take the
best deletion. This proves (1).

## Turning a deletion into progress on arbitrary matroids

Take a reference basis B of rank r. Use its fundamental exchanges
as proposals. For the returned rows A and outsiders X, contract A
and temporarily delete X. The reference basis is now B − A.
An exchange at this basis is feasible exactly when the corresponding
original exchange was feasible, since the contracted rows are fixed
in both bases. Learn all remaining improving edges in expected O(n)
comparisons by [graph correction](../batches/BUCKET_GRAPH.md), since there
are at most two per column.

For every surviving outsider its cheaper reference rows together
with at most two other rows span it. Apply the
[predecessor forest algorithm](../graphic/PREDECESSOR_FOREST.md) to compute
the exact residual optimum F in expected linear comparisons.
This uses an ordinary unweighted matroid and two graphic optimisations.
Restore X. Every rejection outside X persists, so F ∪ X contains
all winners of M/A. The [majority margin](MAJORITY_CORE.md) is

    2(r−|A|) − |F ∪ X| = r − |A| − |X|.

Thus the expected margin is at least r − min(3a+b) − εn.
One can also run the ordinary cover test and use whichever gives
the larger margin. Neither test needs to know the benchmark.

**Sufficient condition for the general conjecture.** Orient to
r ≤ n/2. Suppose on every such input we can choose a reference
basis in expected linear comparisons such that for a fixed δ > 0

    E min(3a+b) ≤ (1−δ)r.

It suffices to assume this only for n < 4(2D+2)r with
D = ceil(2/δ). Take ε = δ/(8(2D+2)) there. The expected margin
is at least δr/2 ≥ r/D. The [majority recursion](MAJORITY_CORE.md)
then yields exact expected O(n) comparisons on all orders. We have
not proved this basis-selection hypothesis. The result for a single
reference basis gives a profitable step, without assuming the
property continues to hold in subsequent minors.

## A perfect matching need not be an obstacle

Take r = 8h with h positive and a rational representation [I | T].
Use the identity basis. Give T diagonal entries 2r. Set each
off-diagonal entry to one if its row or column index is among
the first h, and to zero otherwise. T is invertible by strict
diagonal dominance (inspect a largest coordinate of a hypothetical
kernel vector). Put all T labels before all identity labels.

Every row and column has at least h active neighbours, and the
diagonal is an active perfect matching. The ordinary cover margin
at this basis is zero. Deleting the first h rows and columns leaves
just a matching, so (1) costs at most 4h + εn, giving margin at least
r/2 − εn. This separates the guarantees at the same reference basis.
It is an easy input if one guesses the other basis.

## Checks

[Lean](../../LinearMatroid/StarDeletion.lean) proves threshold feasibility,
the rounding cost, the edge and star charges, the scaled thinning
bound, coordinate projection, descent, telescoping and margin
arithmetic. The probability laws, graph implementation and use of
the matroid reductions are written arguments. Run
`python3 -B scripts/check_star_deletion.py` for exact one-round checks on
all subgraphs of the three-by-two bipartite graph with half-grid
prices. The checker uses thinning rate 1/2 and tests the charge
before substituting the algorithm's smaller rate.
