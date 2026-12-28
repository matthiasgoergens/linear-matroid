# The exact cost of making labels interchangeable

[Sharing a seed across groups](../rivals/BATCH_SEEDS.md) gives the sharp
tradeoff Θ(n + p² + np/t) for prediction with p clone groups and
at most t possible batches. The upper bound extends to hidden
classes of ordered exchanges.

Take an arbitrary matroid M and a public partition into g groups.
How much damage would we do by forgetting all distinctions within
a group? Allow a set precisely when its group counts can be realised
by an independent set of M. Call the new matroid N. Write G and Y
for the minimum bases of M and N in the same strict weight order w.

**Theorem.** Take any assignment p of one gap price to each group.
Write Hₚ for the labels no dearer than their own price. Let Xₚ range
over greedy bases of M in order of group prices, with arbitrary
tie-breaking. For a set A let c(A) be its vector of group counts.
Then

    |G △ Y| = min over p,Xₚ of
              [ |G △ Hₚ| + ‖c(Hₚ) − c(Xₚ)‖₁ ].                (1)

Thus we can measure error using only classifiers and the **original**
matroid. Prices need not be known to the algorithm. There is a useful
sufficient test involving the exchange arrows b → y at G, meaning
G−b+y is a basis, b a winner and y a loser.

**Hidden exceptions.** Suppose that after ignoring some t labels,
group prices classify the remaining labels correctly and p(b) ≤ p(y)
on every remaining arrow. Then

    |G △ Y| ≤ 2t.                                               (2)

Use positions 1 through n for w and gaps 0 through n for prices. The
hypothesis concerns only this order. It requires a consistent price
across all arrows of a group, which can be stronger than the separate
edge conditions in [price blocks](PRICE_BLOCKS.md).

## Algorithmic consequence

Use [block sampling](../adaptive-tests/BLOCK_PILOT.md) on N and [exact repair](../general/KEY_SEAL.md)
on M with prediction Y. With H = 1 + log* n, B = ceil(H log₂²(2H))
and P = B ceil(log₂(2B)), the expected comparisons on each input are

    O(n + P √(B g n) + P |G △ Y|).

In particular g = O(n/(B P²)) and t = O(n/P) suffice for linear
comparisons. There is no additional promise on minors and no need
to locate any exception. On arbitrary inputs the result remains
exact. The grouped call is the singleton-block case of block
sampling, using one hidden bit per group in the formula below.

## Lifting group counts

For a subset z of groups let U(z) denote its union. The rank is

    r_N(A) = min_z [r_M(U(z)) + |A outside U(z)|].

Indeed the [ideal extension](IDEAL_GAP.md#another-route-for-ordinary-sets)
for the equivalence relation of group membership gives a matroid
with this rank. Independence means precisely that the count in each
group union is at most its original rank. Assign one ticket to each
selected label. The [independent representatives argument](IDEAL_GAP.md#move-the-proposed-winners-earlier)
at zero error routes all tickets to independent representatives in
their own groups, proving the stated interpretation. The two matroids
have the same total rank and the same feasible basis counts.

## Why the formula is exact

There are prices q such that H_q = Y and some X_q has counts c(Y).
To see this, for every true prefix A choose the largest minimising
group union U in the rank formula. Such unions increase by inclusion.
Indeed for A ⊆ A' and minimisers U,V respectively, replacing U,V
by their intersection and union cannot increase the sum of the two
objectives by submodularity and prefix inclusion. Hence the union
is a minimiser for A'. This also gives existence of the largest.

At such a cut U is tight at Y, all earlier losers are in U and no
later winners are in U, by the [quota identity](QUOTA_FORECAST.md#the-deterministic-mistake-bound).
When a group enters for the first time at cut i, its winners have
positions ≤ i and its losers have positions ≥ i. Set its price to i
if the i-th label wins and i−1 otherwise. Use zero for the initial
groups and n for any remaining groups. This gives H_q = Y. All
price prefixes are tight at Y, so Y is greedy for q in N. Lifting
its counts to M gives a q-minimum basis X_q since the price cost
depends only on counts.

Compare any p with q. The two [price regions](PRICE_REGIONS.md#1-a-stability-inequality)
are disjoint group unions. The signed discrepancies for q vanish on
both, and the two signed discrepancies for p together are at most
the sum of absolute count differences over the groups. Thus

    |Hₚ △ Y| ≤ ‖c(Hₚ) − c(Xₚ)‖₁.

Triangle inequality gives one direction of (1). Choosing q itself
gives equality.

## Paying once for a hidden exception

Let Z be the ignored set. Change prices on Z only, making its winners
strictly cheapest and its losers strictly dearest. Now G is greedy
for these modified prices, since every exchange points weakly forward
and we may break ties by true order. Restore the group prices using
the same tie-break, obtaining Xₚ in M.

By [inversion matching](../exchanges/INVERSION_MATCH.md) every changed pair
touches Z because the order outside Z stayed fixed. Hence at most
as many bits changed outside Z as inside it. In the sum

    |G △ Hₚ| + |Hₚ △ Xₚ|

an unchanged label of Z costs at most two and a changed one costs
exactly one. Each changed label outside Z costs one since Hₚ agrees
with G there. The sum is at most 2t. Aggregating to group counts can
only decrease the second distance. Apply (1).

The constant is tight. Take a parallel pair and a coloop. Group
the coloop with the dearer parallel element and leave the other
element alone. In order cheap
parallel, dear parallel, coloop, ignoring the coloop allows both
parallel labels to have price one. The relaxation can take both
parallel elements, giving two errors.

[Lean](../../LinearMatroid/GroupPrices.lean) checks the regional count
comparison, triangle inequality, price modification and hidden error
budget given the matching count. The construction of the attaining
prices and algorithmic composition are written arguments.
[Exhaustive tests](../../scripts/check_group_prices.py) minimise (1) directly.
