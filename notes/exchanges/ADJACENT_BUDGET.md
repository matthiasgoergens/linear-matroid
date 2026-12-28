# What changes when two consecutive elements trade places?

[Testing two minors at the same basis](TRIANGULAR_TEST.md) gives linear
matching loss in the pair case at bounded average backwards degree.
Two such tests handle a binary family needing arbitrarily many
adjacent-swap orders. Lean verifies the rank bound.

We want to match disagreements between two greedy bases even after
k labels have been removed from their reversed exchange graphs.
In the [disjoint-pair case](PAIR_BUDGET.md) the known loss here is
O(k log(k+1)). We obtain **at most (1+4h)k** for precedence height h
defined below. The proof counts how often two minors can disagree
about the effect of a swap. One order can test arbitrarily many pairs
that require separate orders in the [common-order argument](DOT_LAYERS.md).

## A rank bound independent of the exchange graphs

Partition a matroid M into U and Z'. Consider greedy scans of U after
contracting some subset of Z' and deleting the rest. In a fixed order
of U, mark disjoint consecutive pairs x,y. For each marked pair require
two choices of contractions, possibly different at every mark.

* In the first scan x wins, but loses if moved just past y.
* In the second scan x has the same membership either way.

Then the number of marks is at most

    λ(Z') = r(Z') + r(U) − r(M).

Indeed let S be the prefix before x,y and set g(S) = r(S ∪ Z') − r(S).
Diminishing returns makes g nonincreasing. If it is constant from S to
S+x+y, it is constant along both two-step paths. In particular the
rank increment of x over S equals that over S ∪ Z', hence also over
every intermediate set. The same holds over S+y. Thus both scans
agree on x in both orders, a contradiction. Each mark spends at least
one unit of g, and g(∅) − g(U) = λ(Z').

[Lean](../../LinearMatroid/AdjacentBudget.lean) proves the strict drop and
the chain bound from the rank hypotheses, even allowing gaps between
marks. The application to exchange graphs below is a written proof.

## Which swaps can we test together?

Use the [pair reduction](PAIR_BUDGET.md). After contracting common
winners and deleting common losers, the greedy bases G,H for orders
P,Q are complementary of size d. Assume that after removing k labels
the reversed G exchanges are disjoint. Keep all s such pairs bᵢ,yᵢ
in U, with bᵢ in G. By [inversion matching](EXCHANGE_PACKING.md)
we put aside t = d−s ≤ k labels per side in Z'. On U form A by
contracting the G labels of Z' and deleting the rest of Z'. Form B
similarly using H. Call the components of the reversed H exchanges
on U columns. A pair is bad if its endpoints belong to different
columns. Every other pair already gives a surviving inversion in
both required components.

Form a directed graph D on U with the following fundamental exchanges
oriented from basis member to outsider.

* At G ∩ U in A keep bᵢ → yⱼ for i ≠ j.
* At H ∩ U in B keep yⱼ → bᵢ whenever the endpoints lie in different
  columns.

Both P and Q respect D. Indeed the fundamental graphs are induced by
the fixings, and all edges reversing in the other order were omitted.
Paired endpoints occur in opposite orders in P and Q, so neither
can reach the other in D.

In **any** linear extension T of D, the [zero crossing theorem](IMPROVING_CUTS.md)
applies twice. In A greedy takes the earlier endpoint of each pair,
since the local two-element minor permits either choice. In B greedy
is a union of independent column answers. Swapping consecutive
endpoints of a bad pair preserves D and every within-column order.
It switches the A winner while leaving the entire B answer unchanged.
Thus each such pair qualifies for the rank bound.

We can test a collection together exactly when identifying each of
its pairs in D leaves an acyclic graph. A topological order expands
to the required order, and conversely consecutive blocks collapse
to a topological order. Leave every unselected vertex in the graph.
If c tests cover the bad pairs, the matching loss is at most

    t + c λ(Z') ≤ (1+2c)k.

These are proof orders. We need no new weight comparisons to justify
the inequality.

## Bounded height

Assign levels 1 through h strictly increasing along arcs of D. For
each level a group the bad pairs with bᵢ at level a into two tests.

* If yᵢ has level at least a, every nonempty directed path between
  selected pairs ends at a y. A path from pair i to pair j therefore
  implies yᵢ precedes yⱼ in Q, since Q puts yᵢ before bᵢ.
* If yᵢ has level below a, every such path starts at a y. It implies
  yᵢ precedes yⱼ in P, since P puts bⱼ before yⱼ.

A cycle after identification would concatenate such paths and violate
the indicated strict order. Hence c ≤ 2h. No bound on column size is
needed. This gives a linear loss for bounded h, but leaves unrestricted
height open.

## Opposed chains in a binary matroid

For n ≥ 2 use n main pairs (bᵢ,yᵢ) indexed from 0, and two helper
pairs (cᵢ,zᵢ), (vᵢ,wᵢ) per gap i from 0 to n−2. First coordinates
belong to G, second coordinates to H. Write s = 3n−2. Prescribe the
following two s by s binary support matrices in corresponding pair order.

* A₀ has G rows and H columns, all diagonal entries and the additional
  arcs bᵢ₊₁ → wᵢ and vᵢ → yᵢ. Its off-diagonal part squares to zero.
* D₀ has H rows and G columns, with just yᵢ → cᵢ, zᵢ → bᵢ₊₁ and
  wᵢ → vᵢ.

To realize both in one matroid add s extra labels per basis. Make H
the coordinate basis and give G the following columns over GF(2),
ordinary labels first on each side.

    [ D₀           I ]
    [ A₀⁻¹ + D₀    I ]

Adding the top block row to the bottom proves invertibility and shows
that the upper left block of the inverse is A₀. Thus the two induced
fundamental graphs have precisely the prescribed supports.

Put extra G labels first and extra H labels last in P, and vice versa
in Q. Between these extremes use the following orders.

* P starts with all v, then bᵢ,yᵢ in increasing index order with
  cᵢ,zᵢ inserted in gap i, then all w.
* Q starts with all z, then yᵢ,bᵢ in decreasing index order with
  wᵢ,vᵢ inserted between indices i+1 and i, then all c.

P respects every G exchange and Q every H exchange, so these are
genuine greedy bases. Removing the extra labels leaves exactly the
diagonal pairs reversed at G and only wᵢ → vᵢ reversed at H.
The main and c,z pairs are bad.

The [common-order test](DOT_LAYERS.md) requires its two admissible
orders P' and Q' to respect respectively

    bᵢ → yᵢ → cᵢ → zᵢ → bᵢ₊₁
    yᵢ₊₁ → bᵢ₊₁ → wᵢ → vᵢ → yᵢ.

Thus the b indices increase in P' and the y indices decrease in Q'.
Each test covers at most one main pair. Lean proves this last order
implication in `obstruction`. In contrast D has height three, and
**P itself** on U tests all bad pairs consecutively in one scan.

Here t = s, so the example only rules out a universal constant
common-order cover. It gives no superlinear loss lower bound.
Taking a direct sum with arbitrarily many unbroken two-element
pairs makes k/d arbitrarily small while preserving the obstruction.

[Executable checks](../../experiments/opposed_orders.py) verify the matrices,
exchange orientations, chains and single test for n up to 64 on
selected sizes. The general construction above is proved on paper.
