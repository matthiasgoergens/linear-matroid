# Cancel balanced paths before testing pairs

[Port nominations](PORT_NOMINEES.md) replace lifted tests by a single batch of votes and bound all false nominees simultaneously.

[Freezing failed screens](FROZEN_SCREENS.md) charges actual failures and gives linear cost even for some unbounded families of strong marked edges and disjoint claws.

The [projection cache](PROJECTION_CACHE.md) pays for common labels
until they retire. Its copied rows can survive logarithmically many
passes. We can instead make almost every repeated visit pay for a
new contact, a retirement or a pair of exposed paths. This lets us
combine [two-contact screens](PIVOT_SCREEN.md) with repeated
[triple tests](PIVOT_TRIPLES.md) on the original graph.

## Result

Minimise in strict order at reference B with optimum G. Use X = B−G,
Y = G−B and k = |X| = |Y|. Assume the graph H of improving exchanges
between X and Y has maximum degree two. An active contact is any
improving exchange at B. The other labels are common.

Here is a parameter of the input, used only in the proof. In each
orientation make a simple graph on the changed columns Y. Each row
may supply at most one edge, any pair of its active contacts in Y.
Use distinct pairs. Mark an edge if its supplying row has at least
three active contacts in Y. Such a row must be common. Include the
reversed dual orientation in the following maximum.

Let d be the largest edge connectivity of any subgraph containing
a marked edge, over all these choices, zero if none. Edge connectivity
here means the minimum size of a nontrivial edge cut of that subgraph.
A disconnected subgraph has connectivity zero. One can upper bound
d by allowing every row to supply every pair simultaneously.

**Theorem.** Expected O(n + k d) comparisons suffice. A sharper
bound is O(n + n log₂(1 + kd/n)) for n positive. In particular
bounded d suffices for linear cost. No assignment of contacts,
connectivity bound, marking or knowledge of the changes is needed.
As usual charge separately for choosing B. Verify the proposal and
fall back on failure, interleaving the general solver to cap cost off
promise. The degree condition on H is used for correctness of the
speculative run. The condition on d is used only for cost.

For example take the [binary path](CHANGED_PIVOTS.md#why-a-constant-number-of-rounds-is-too-much-to-expect)
and designate some columns as a set Q. Add extra unit rows with
ones in any pairs in Q, even all pairs with arbitrary multiplicities.
Also add arbitrary copies of triples, each using one vertex of Q
and two private columns outside Q (private to the triple type).
Order the extra rows after the columns and before the original rows.
The columns and extra rows form the optimum by triangularity on the
original rows. Each marked edge has an endpoint outside Q of degree
at most four in the graph of all pairs: two path neighbours and two
from its triple. Hence d ≤ 4 even with arbitrarily dense clean
parts and arbitrarily many disjoint triples. Copies of the central
row in the cache example have no third contact, giving d = 0 there.

## A pass

Use the alternating [single-extension algorithm](PROJECTION_FAN.md)
with the [forest cache](PROJECTION_CACHE.md). Work in the orientation
of the current pass. Let C be the certified winning columns at entry,
m = k−|C|, and P the rows dropped in the optimum on B ∪ C. Record P,
apply the cache retirement rules, and freeze C for the following
tests. Do the usual single extensions as well. Add fresh certificates
at the end of the pass, in both polarities, retaining old ones.
The deficit in the next orientation is at most m/2.

We test all still unclassified **rows** in this pass. A row's key
is its set of active contacts in C, of size at most two. A paid
event at a tested row is either its retirement as common or the
discovery of an active winning column outside C touching that row.
Across the run a row can pay at most three times: two new contacts
and one retirement, since a third contact forces retirement. Count
at most one event per label per pass.

### The balanced paths

The induced active graph on P and C has a perfect matching by the
[projection matching argument](PROJECTION_ROUTES.md#what-an-exact-projection-misses).
Its degrees are at most two. A key vertex has degree one here:
it is matched, and two neighbours in P would have retired the row.
Its component is therefore a path with equally many rows and columns.
It has that unique column end and a row end. Call the column end
the port of this path.

Call a port exposed if we exhibit an active edge from a row of
its path to a winning column outside C. Only the row end has room
for such an edge. The paths are disjoint and each of the m missing
winning columns has degree at most two in H. Thus **at most 2m ports
can be exposed**, regardless of how many completed paths exist.

### One cocircuit query

Take one test row and cancel all its key paths. Or take two test
rows sharing a designated primary port, include the primary column
alone, and cancel all their other key paths. Take unions so a path
is used only once. Cancelling a path means releasing its P rows
and including its C columns. In both cases release the test rows
too. Hold the other B rows fixed.

The fixed rows together with the included columns have rank at most
rank(B)−1. Each path contributes equally on both sides, and the one
or two test rows pay for zero or one additional columns. Extend
their span to a hyperplane by adding basis rows. Find the cheapest
label outside it. This cocircuit minimum is a global winner.

* A returned row must be a test row, since released P rows lose.
  This pays for a retirement.
* A returned column has an original fundamental neighbour outside
  the hyperplane, since its fundamental support spans it. It is
  cheaper than that neighbour. It cannot be in C: every active
  contact in C of every released row was included, by the keys
  and the definition of a path component.
* If the neighbour is a test row we have a paid event. Otherwise
  we have exposed one of the cancelled paths.

These arguments let us query only the test rows and unclassified
columns outside the hyperplane. All other possible winners have
been excluded. The outside neighbour can be found by structural
tests. Each batch thus costs expected linear comparisons in the
unclassified population, even for arbitrarily long paths.

### From visits to distinct pairs

1. Run the one-row tests. For every unpaid row designate the port
   exposed by its test as primary.
2. Pair unpaid rows with equal primary port. Leave at most one
   singleton per exposed port. Run the two-row tests. Each pair
   pays once or exposes a secondary port of one of its rows.
   In the latter case select that row as a witness. It has two
   distinct exposed ports as its whole key.
3. Keep one representative per distinct witness key. Among the
   others with each key take disjoint triples, leaving at most two
   more per key. The [triple query](PIVOT_TRIPLES.md#from-one-failed-pair-to-one-witness)
   pays once per triple: release three rows and include their two
   key columns. Again no member of C can be the returned column.
   The representatives are disjoint from these tests.

## A single screen after splitting small cuts

Let v be the total number of exposed ports and g the number of
representatives. Use their keys as edges on these v vertices. Skip
this stage if g = 0. Put t = floor(g/(2v)). Recursively split along
any nontrivial cut of size at most t until none remains. Set aside
the crossing edges. At most v−1 splits remove at most tv ≤ g/2 edges.
This costs no weight comparisons.

Apply the [lifted screen](PIVOT_CLAWS.md#lifting-the-screen-on-any-matroid)
to all remaining representatives at once, using the union of their
key vertices as coordinates. At most v representatives are kept by
the projected solve. Test every proposed rejection by its lifted
circuit and count a retirement when the test returns the row itself.
A different return reveals a third active winning contact at some
representative. In particular its edge is marked. No column of C
can cause this failure, since the two active C contacts are exactly
the key. Thus these lifts also need only unclassified columns and
the tested rows. The screen costs expected O(g+v) comparisons.

Write p for the number of successful retirements in this screen.
If every lift succeeds, g ≤ g/2+p+v. If one fails, the final piece
containing that marked edge has edge connectivity greater than t.
So t < d and g < 2dv. In either case

    g ≤ 2p + (2d+2)v.

The algorithm never has to decide which representatives have an
invisible third contact. The cut threshold is chosen from the
observed counts alone.

## Total cost

Let w be the number of tested rows, a the number paying individually,
b the number of pairs paying directly, h the number of triples and
f the witness count. Then

    w ≤ a + 2(b+f) + v,      f ≤ 3h + 3g,
    w ≤ 12(a+b+h+p) + (12d+13)v.

All four payments use disjoint rows. Their sum over all passes is
at most 3n. The second term is O((d+1)m) per pass since v ≤ 2m.
Also w ≤ n, so we can cap that term at n. The deficits start at k
and at least halve. Their sum is at most 2k, and summing the capped
terms gives O(n + n log₂(1 + kd/n)) by splitting at the first
uncapped term.

The cache cost includes unclassified columns too. They become the
tested shore on the next pass. Any lost in between are classified
once and for all. Likewise rows retired just before their tests
cost at most n extra visits in total. Charge a final unfinished
pass separately at O(n). The cache already pays only O(n) for
certified changes and forest maintenance. This proves both bounds.

A remaining obstruction is a dense graph of distinct keys where
many representatives could still have a third hidden contact.
The proof bounds this by d even if the hidden contacts are cheap
to discover by other means.

[ProjectionPorts.lean](../../LinearMatroid/ProjectionPorts.lean)
checks rank room, the outside support argument, the split budget
and both charging inequalities. The path decomposition, comparison
algorithm and overall summation remain written proofs.
