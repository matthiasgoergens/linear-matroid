# One private pivot search per target

[Fixed forecasts](../repair/CLONE_FORECAST.md) can leave almost every label unresolved even with adaptive global cuts and collateral pivot certificates on a connected nested matroid.

[Private forecasts](../repair/PRIVATE_FORECAST.md) let every label choose a different successful proposal, with logarithmic comparison cost in the list size for bounded pivot depth.

For each target b choose **its own** reference basis B containing b.
Minimise in strict order. Form the fundamental graph of B with an
edge j,y when B−j+y is a basis. At b's weight retain just

    rows j at least as dear as b,   outsiders y strictly cheaper than b.

Write R,C for the rows and outsiders of the component containing b.
Define the local budget

    d(b) = r((B − R) ∪ C) − |B − R|.

It counts independent dimensions, even when both shores are large.
The search need never find this graph, any threshold set, or d(b).

**Comparison theorem.** On n labels we can decide all targets with
d(b) ≤ k in expected O((1+k)n) comparisons on each fixed order.
Other targets may remain undecided. Every answer returned is exact.
Moreover the algorithm can certify additional winners and losers along
the way. The same batch bound holds for O(n) questions in **different
matroids on the same keys**, including different minors and reversed
duals. Each question uses its own local rank. Loops are immediate.

For the arbitrary matroid goal it suffices to choose such bases in
expected linear comparisons so that a constant fraction of targets
have bounded local budget in expectation in the following sense.
For fixed k and δ > 0, require E #{b : d(b) ≤ k} ≥ δn on every
instance. Then contract certified winners, delete certified losers
and repeat on the remaining minor. The expected sizes fall geometrically.
The missing step is a universal preparation. Even on a uniform matroid
the wrong reference can have linear local budget at almost every row.

## Algorithm

Keep a separate current basis D for each target, initially B.
In one round do the following in parallel.

1. Find the cheapest y that can replace b in D, allowing b itself.
   If y = b, report b as a winner and stop this search.
2. Find the dearest j in D replaceable by y. Report y as a winner
   and j as a loser. Replace j by y in D. If j = b stop this search.

Indeed y is a minimum of a fundamental cocircuit. The hyperplane
spanned by D−b contains every cheaper label and excludes y.
In step 2 the fundamental circuit of y contains b, so j ≥ b > y
in price. The remaining circuit elements are all cheaper than j,
and hence j loses. All reports concern the original problem of this
search. The updated bases need never agree across searches.

Each step costs expected O(n) comparisons by [batched set extrema](../../THEORY.md#verification-and-sampling).
Take k rounds and one final first step. The searches also permit
individual choices of which way to orient the matroid, since we
can batch minima and maxima separately. For a target outside a
common basis use its complement in the reversed dual.

## Why the original component pays for every swap

For this bound we may offer **any** y cheaper than b replacing b,
and remove **any** j at least as dear as b replaceable by y. Such
moves need not certify the intermediate labels. All swaps insert
an original outsider and remove an original row because newly
inserted elements are cheap and removed elements are dear.

Let V = B − R. Inductively D contains V and is contained in B ∪ C.
A cheap outsider outside C has all its original fundamental neighbours
in V, so is spanned by V and cannot replace b. Thus y belongs to C.
For any dear original row i outside R, no member of C could initially
replace i. Hence D−i lies in the hyperplane spanned by B−i, and spans
it by equal rank. In particular y cannot replace i now either. Thus
j belongs to R, maintaining the invariant, including a final swap of b.

The inserted labels stay in D, independent over V. There are at most
d(b) of them. This argument also works with any union of whole
components containing b. Taking all gives the ordinary deficit
r(P)−|B ∩ P| for the prefix P strictly before b.

This is a local variant of [rank profile pivots](../exchanges/RANK_PROFILE.md).
Reciprocal pivots there preserve a whole matching. Here a proposal
need not be reciprocal, and different targets may require incompatible
basis changes. Compared with [projected arrivals](PROJECTED_ARRIVAL.md),
the retained graph enforces both cutoffs at once and the bound charges
rank. The dependence on the budget here is linear, not logarithmic.

## What can an optimal choice of pivots accomplish?

Consider a game with the whole order known to both players. The
attacker offers any cheaper y replacing b. If none exists b wins.
The defender must reply with a strictly dearer j than b replaceable
by y, and D becomes D−j+y. If no reply exists, b loses and we count
the terminal swap D−b+y. In particular the defender may not give up
while there is a reply.

The terminal decisions are correct by the same hyperplane and
circuit proofs. The rank budget guarantees termination. Hence the
outcome is fixed. What varies is the cost of getting there.

Let P consist of labels cheaper than b. Give each label an arbitrary
nonnegative cost c. In a loss charge each offered y, including the
last. In a win charge each reply j. The two characterisations below
also give the shortest number of swaps by taking unit costs.

**Game theorem.** If b loses, the attacker can force total cost at
most

    min c(L − B)   over L ⊆ P spanning b.

If b wins, the defender can force total cost at most

    min c((B − b) − W)   over W ⊇ P not spanning b.

No play can cost less, even with cooperation. Equivalently minimise
over cheap circuits through b, charging their outsiders, or dear
cocircuits through b, charging their other original rows. Here the
price condition excludes b itself. For the latter equivalence extend
a nonspanning W to a hyperplane missing b by extending a basis of W
together with b to a basis, then dropping b and taking closure.

**Loss strategy.** Fix a minimising L. At every turn some y of L
lies outside the hyperplane of D−b since L spans b. Offer it. No
previously offered element can be offered again. Any reply preserves
the same strategy. Conversely at the terminal swap the support of
the last y except b, together with y, is a cheap spanning witness
whose outsiders were all offered.

**Win strategy.** Fix a minimising W. Every offer y lies in W.
The fundamental circuit through b and y must have some j other
than b outside W, else W spans b. This j is dearer than b and is
an original row. Reply with it. No reply repeats. Conversely at a
winning terminal basis the hyperplane of D−b contains P and all
original rows except b and the replies. It gives the lower bound.

The two optima have a direct interpretation in the
[projection union problem](UNION_BARRIER.md). In a win the minimum
number of original rows to release so b wins, including b, is one
plus the unit game value. Indeed force the other rows and run greedy.
The test for b is independence over P and the forced rows. In a loss
the minimum number of rows to release in the reversed dual for b to
win there is the unit game value itself. The released rows there
are original outsiders. Equivalently, delete all other outsiders
in the primal and require b to lose. Thus the [two-row solver](TABLE_ROUTE.md)
already recognises wins of value at most one and losses of value at
most two in linear expected comparisons for a common reference.
The game does not by itself compute the optimum strategy.

## Blind extrema can take arbitrarily longer

Take binary coordinate rows b,e₁,…,eₘ. Give columns yᵢ = b+eᵢ
and one parallel copy of b. Order all yᵢ first, then the copy,
then b, then all eᵢ. The extremal search offers every yᵢ in order,
dropping its eᵢ, before finally using the copy. Every as-yet unused
column still has its original support. Offering the copy first
would force an immediate loss.

For a win add a coordinate z, omit the copy, and take yᵢ = b+z+eᵢ.
Order all yᵢ first, then b, then z, then all eᵢ. The extremal
replies drop all m private coordinates. Instead reply to the first
offer by removing z. Every other column is then spanned by that
first column and the two relevant private coordinates, leaving
no further offer. Again the optimal value is one. These examples
separate strategies for a single target, with no comparison lower
bound for finding the basis.

## Checks

[TargetPivot.lean](../../LinearMatroid/TargetPivot.lean) proves the two
extremum certificates and the whole trace rank bound directly from
rank axioms. A basis is represented by an order selecting it.
[TargetGame.lean](../../LinearMatroid/TargetGame.lean) proves existence of
the forcing moves and terminal witnesses. The cost summation,
projection equivalence and comparison batching are written arguments.
[Pivot checks](../../scripts/check_target_pivots.py) test the trace and
[game checks](../../scripts/check_target_game.py) independently enumerate unit-cost and weighted
strategies and certificates on all four-label instances and random
binary instances.
