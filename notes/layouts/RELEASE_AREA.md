# Can one release witness all the bad gaps?

[Dyadic rectangle completion](TILE_PIVOT.md) gives linear expected
comparisons for representable matroids when one prescribed release
per level has linear area. The final optimum alone need not control
those releases.

[Colour pooling](../cuts/COLOUR_POOL.md) bounds the distinct external winners
for q consecutive blocks by O(√(qD)) and constructs reusable local
shortlists with a logarithmic number of fixed release requests.

[Gap sweep](GAP_SWEEP.md) recovers all the extremal answers in
expected O(n log₂(2 + W/n)) comparisons.

Fix a layout of n ≥ 1 labels and take its greedy basis B. Prices
have an unrelated strict order, cheapest first. For a release S let
G(S) be the cheapest basis agreeing with B outside S. With Aᵢ the
first i labels define

    dᵢ(S) = |B ∩ Aᵢ| − |G(S) ∩ Aᵢ|
    D = max_S Σᵢ dᵢ(S)         W = Σᵢ max_S dᵢ(S).

All areas use **original positions**, including frozen labels.
Always F ≤ D ≤ W, where F is [full-release area](LAYOUT_SLACK.md).
The [parallel triples](RELEASE_RANGE.md) separate F and D quadratically
versus linearly.

**Theorem.** Let h count transitions from outsider to B in the
cheap-first price order. Then

    W ≤ min(h, 1 + 4 ceil(log₂ n)) D.

The h bound holds even with arbitrary nonnegative weights on gaps.
In fact h explicit releases cover the entire profile pointwise.
For h = 1 a single release attains every maximum. In general I
don't know whether W/D is bounded by an absolute constant.

## Why the maxima cannot always be shared

Use binary columns in layout order a, b, x = a+b, y = b with a,b
independent. Prices satisfy x < a < y < b. Releasing a,x gives
deficits (1,1,0) and releasing b,y gives (0,1,1). To attain both
end gaps the basis must omit a and contain y. The only possibility
is x,y. This requires releasing everything and then x,a wins instead.
Thus W = 3 and D = 2. Adding many loops in the two end gaps makes
the ratio approach two.

## Cover by price thresholds

For each counted transition take the cheap prefix P just before it.
Among bases containing B ∩ P and contained in B ∪ P choose C by
reverse-layout greedy on the free labels. It simultaneously minimises
every layout prefix count under these constraints, since it fills
every suffix to the available rank after contraction. And
G(B △ C) = C. All entrants are cheaper than every displaced row,
so once the common labels are fixed, greedy takes all entrants.

Fix one gap. Its [extremal release](RELEASE_RANGE.md) frees just
rows on the left and outsiders on the right. Let H be the resulting
basis. Pair entrants H − B with displaced rows B − H in cheap-first
order on each list. Every entrant is cheaper than its partner since
greedy takes at least as many labels in each price prefix as the
feasible reference does. Each pair straddles a counted transition.

At P the number of straddling pairs is |H ∩ P| − |B ∩ P|. To
see this much deficit is available under the constraints for C,
start with H ∩ P and force in the missing rows of B ∩ P. Keep
all common rows H ∩ B as well. The starting set including common
rows is independent, and each forced insertion needs at most one
entrant discarded by circuit exchange. Complete to a basis from B.
At least the stated excess of entrants survives, all on the right,
and all missing rows are on the left. Reverse greedy can only do
better at this gap. Sum over transitions. This argument never
assumes a simultaneous exchange for a prescribed subset of pairs.

## Packing disjoint intervals

Take disjoint layout intervals and choose any release separately
inside each, freezing everything else to B. Their **union** attains
at least each local deficit throughout its own interval.

Indeed in the minor for the union, with unreleased rows contracted
and unreleased outsiders deleted, the free layout basis is the
released part of B. At each original gap its deficit equals the
lifted deficit because the frozen rows cancel. Shrink this minor
to one interval by contracting earlier free labels and deleting
later ones. Contracting the earlier free layout rows already spans
all earlier free labels. Later free layout rows can be contracted
instead of deleted without changing the interval ranks, since they
are independent modulo the whole prefix through the interval.
This gives precisely the individual problem. Apply
[interval monotonicity](LAYOUT_SLACK.md#why-errors-do-not-propagate-down-the-recursion)
in the union minor, retaining duplicate gaps. In particular the sum
of the separately attained areas is at most D.

## Paying for doubling a window

Number positions from zero. Write wᵢ(r) for the maximum deficit at
gap i using releases only in [i−r,i+r), clipped to the layout.
It is attained by freeing just left rows and right outsiders there,
by applying the extremal release theorem after freezing the rest.
At radius one positive gaps require adjacent row-outsider pairs.
These pairs are disjoint so Σᵢ wᵢ(1) ≤ D.

Take the extremal release at radius 2r. Count f changed labels
outside the radius r window. Then

    r (wᵢ(2r) − wᵢ(r)) ≤ r f ≤ area of this release.

For the first inequality freeze the unchanged far labels first.
The optimum stays feasible. Fix each remaining far label to its
reference bit in turn. A single forcing changes the greedy basis
by at most one exchange, by moving the label first or last in
greedy order and using persistence of the other winners or losers.
The reference stays feasible throughout. For the second inequality
every displaced row lies left and every entrant right. Area is
the sum of their distances to the cut (coordinate i), so each far
change contributes at least r.

For any one residue of i modulo 4r the larger windows are disjoint.
Pack them, sum over residues and cancel r. Each doubling therefore
adds at most 4D to the sum of the maxima. Radius at least n covers
everything, proving the logarithmic bound.

## Consequences and limits

In the [range algorithm](RELEASE_RANGE.md) one can now substitute
an estimate of D alone. For L = min(h, 1 + 4 ceil(log₂ n)), the
expected comparison bound becomes

    O(n (1 + log₂ log₂(2 + LD/n))³).

Indeed for a = LD/n at most n/2^j gaps exceed 2^j a. On successive
bands the double logarithm grows at most additively by O(j+1),
whose cube is summable against 2^(−j). Zero area is immediate.
Neither D nor h is needed by the algorithm. This gives linear
comparisons for LD = O(n). It does not give linear comparisons
for arbitrary layouts, and the separate [full-area algorithm](LAYOUT_SLACK.md)
can give a stronger rate when only F is small.

[Lean](../../LinearMatroid/ReleaseArea.lean) checks the shell arithmetic
and the residue sum through the final dyadic bound assuming the
per-residue packing inequalities. The matroid packing argument
and price cover above are written proofs. The [test](../../scripts/check_release_area.py)
enumerates all releases on small binary and Vámos instances, checks
each residue bill and constructs the price cover.
