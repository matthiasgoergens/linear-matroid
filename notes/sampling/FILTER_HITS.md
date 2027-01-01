# What can one basis hide from all its single exchanges?

Fix a reference basis F. Report the optimum on F+x for every outsider
x. In the reversed dual do the same on the complementary basis.
Equivalently, report the dearest member of every fundamental circuit
and the cheapest member of every fundamental cocircuit. Include the
distinguished element itself in each test. These reports cost expected
O(n) comparisons by [batched extrema](../../THEORY.md#verification-and-sampling).
We study the information in the reports alone, with public tie breaks.

**Exact criterion.** The reports determine the optimum on every order
if and only if any two different outsiders with a common exchange
partner in F are parallel. Thus in a connected nontrivial component
the successful case consists of a circuit with one of its elements
possibly replaced by a parallel class.

**Worst residual.** There is an exact formula using the bipartite
fundamental graph of F. It applies to the size of the remaining
problem, to the diameter of its bases, and even to its optimal
worst-input expected comparison cost. In particular an arbitrary
matroid on n labels can survive intact behind just two extra labels,
even within a fixed field of representation.

## First, a general adversary for fixed sets of reports

Take any two fixed families of queries. For each specified circuit
we see its maximum, a certified loser. For each specified cocircuit
we see its minimum, a certified winner. For the moment the query
family is fixed independently of the unknown order.

Consider all **disjoint** pairs W,Z such that

* W meets every queried cocircuit,
* Z meets every queried circuit.

For any minor-monotone numerical parameter f, the largest possible
value of f on a residual matroid after these reports is exactly

    max_{W,Z} f((M/W) ∖ Z).                                   (1)

Use the [residual order theorem](FILTER_ORDERS.md) to interpret this
as the cost of the remaining comparison problem. The actual sets
reported always form such a pair. Conversely shrink each set of a
proposed pair to an inclusion-minimal hitting set. This only takes
back contractions and deletions, so it cannot decrease f. Put the
smaller W first in cheap-first order, the smaller Z last and the
remaining labels in any order. Every queried extremum is in the
corresponding set. Every selected label has a private query meeting
its hitting set just there, so is reported. In particular minimality
and disjointness already imply independence of W and coindependence
of Z. The two sets of extremum inequalities are simultaneously
realisable.

For a restriction query add all its circuits to the maximum family.
For a contraction query add all cocircuits disjoint from the
contracted set to the minimum family. The same formula holds with
just the returned bases. Indeed greedy rejects exactly the maxima
of contained circuits, with the dual statement for acceptances.
There is no need to compute the individual extrema in this version.

Examples of f include ground size, largest basis distance and exact
comparison cost. For distance, bases in a minor lift by the same
fixed additions to bases of the parent. For cost, put contracted
elements first, deleted ones last, and simulate all comparisons
involving either set for free. Thus (1) also works for a randomised
continuation facing worst-case inputs. The initial fixed queries
do not depend on private coins here.

## Deterministic adaptive rounds

There is also a recursion for the model where a round chooses a
batch of extrema on the current minor, observes the answers, and
fixes all reported labels before the next round. Give each permitted
batch a public nonnegative cost. For a deterministic strategy the
optimal worst-case cost is the minimum over batches of

    batch cost + max_{attainable W,Z} value((M/W) ∖ Z).

Stop for free when the basis is unique. Use nonempty batches, so
recursive instances shrink. Unsolvable instances have infinite
value. The lower bound follows because every order of the new
minor is possible after each specific reply. The upper bound
chooses an optimal continuation on that minor. This recurrence
does not give the adversary access to future private coins.

Here one can enumerate **all** attainable pairs without enumerating
orders. Test disjointness and both hitting conditions. For W, start
with the cocircuits. Repeatedly remove a label of the remaining W
that is alone among those labels on some query. Keep the queries
unchanged. Require that this process empties W. Apply the same
test to Z using the circuits. To see necessity, in every nonempty
subset of reported winners, the dearest has a witnessing query
containing no other member of the subset. The losers obey the
reversed rule. This proves that arbitrary choices work. Conversely
use the removal order from dearest to cheapest on W, and from
cheapest to dearest on Z. With W first and Z last each witness
reports the designated label. For example a nonminimal hitting
set can be attainable, but a single extremum query cannot report
two labels. Formula (1) needs no peeling because its continuation
parameter is minor-monotone.

## Specialising to one basis

Draw the graph with rows F and columns X = E−F. Join b and x when
F−b+x is a basis. Let N(T) denote the union of open neighbourhoods
of vertices in T, so some vertices of T can belong to N(T).

Enumerate all T such that T ⊆ N(T), including the empty set. This
means there are no isolated vertices in the subgraph on T. Form

    W_T = (X ∩ T) ∪ (F − N(T)),
    Z_T = (F ∩ T) ∪ (X − N(T)),
    M_T = (M/W_T) ∖ Z_T.

**Formula.** The maximum in (1) is exactly max_T f(M_T). In particular
the greatest number of labels left unreported is

    max_T |N(T) − T|.

To see this, call a selected label contrary if its reported status
disagrees with F. For a hitting pair W,Z the contrary labels are
T = (W ∩ X) ∪ (Z ∩ F). Each row either belongs to W or has a
neighbour in W ∩ X by the cocircuit condition. Each column either
belongs to Z or has a neighbour in Z ∩ F. Disjointness forces every
contrary label to have a contrary neighbour. All labels outside
N(T) are selected in agreement with F. This gives W_T ⊆ W and
Z_T ⊆ Z. Conversely the displayed pair is disjoint and meets every
required set. It may have redundant choices, which is why (1)
allows nonminimal pairs.

One sufficient condition for a general linear algorithm on a
minor-closed class follows. If on every nonempty minor we can find
a basis with max_T |N(T)−T| ≤ (1−δ)n for fixed δ > 0, repeatedly
make these reports and recurse on the residual. Sizes decay
geometrically on every input. A bounded maximum degree Δ in the
chosen graphs suffices since each vertex of T uses at least one
edge inside T, giving |N(T)−T| ≤ (Δ−1)|T| for Δ ≥ 1. The formula
also tests graphs of unbounded degree directly. Alternatively
[small residual diameter](FILTER_ORDERS.md#exact-cost-of-leaving-guesses-unresolved)
can suffice in one round even if many labels remain unreported.

## Classifying complete recovery

Parallel outsiders have identical neighbours by exchange. If all
outsiders sharing a neighbour are parallel, each nontrivial component
therefore has a single parallel class of outsiders and their common
support. The component is the circuit on that support and one
outsider, with extra parallel copies. Components split as direct
summands since each is spanned by its own basis rows. Loops and
coloops need no tests.

In such a component keep all rows unless the cheapest outsider beats
the dearest row, in which case swap those two. In the latter case the
dearest row is reported by a circuit and the cheapest outsider by
its cocircuit. In the former case all circuit maxima are outsiders.
Thus the reports suffice.

Conversely let independent outsiders x,y share row z. Extend x,y
to a basis using F−z. This is possible since F−z+x already spans.
Exactly one further row b of F−z is omitted. Contract F−{b,z}
and delete all other outsiders. In this rank-two minor both x,y
can replace z and they are independent. At least one of them,
say x, can also replace b, since otherwise both would be parallel
to z. Thus with T = {z,x}, the two labels b,y belong to N(T)−T.
The minor M_T still contains a parallel pair as a minor. Project
away the other remaining rows by contraction and other columns
by deletion. This is exactly the rank-two example with x contracted
and z deleted. Both b and y are nonloops after this contraction,
since b,x and y,x were bases. Hence the maximum residual diameter
is positive by (1).

## Hiding an arbitrary ground set

Given any matroid L with basis B, freely extend by z, then freely
coextend by w. Use F = B+z. For clarity the first extension is the
direct sum with a fresh coloop truncated to rank r(L). The second
is that operation in the dual. A basis of the coextension containing
w is w plus an old basis. One omitting w is any old spanning set
of size r(L)+1. Thus z can be exchanged for every outsider and w
can replace every row. For T = {z,w} all original labels are live
and M_T is L. With w cheapest and z dearest these are the only
reported labels. The construction works also at rank zero.

For a representation [I | A] over any field there is a direct
same-field construction. Give the new reference basis the old
basis coordinates followed by z. In the nonbasis block use the old
columns followed by w, with matrix

    [ A + 11ᵀ    1 ]
    [    1ᵀ      1 ].

Each 1 denotes an all-ones vector of the appropriate size or a
scalar in the bottom corner. Contract w by subtracting its column
from each old outside column and removing the last coordinate.
Deleting z leaves the original representation. This need not be
the free extension above. Both constructions use a **specified**
reference basis. They do not rule out choosing a better basis
from the unweighted structure or retaining internal comparisons.

## Checks

[Lean](../../LinearMatroid/FilterHits.lean) verifies the private-query
and extremum realisation arguments for a minimal hitting set and
the two directions of the graph reduction. [FilterOrders](../../LinearMatroid/FilterOrders.lean)
verifies the simultaneous permutation step. The minor argument,
classification and embeddings are written proofs.

[Exhaustive check](../../tools/check_filter_hits.py) compares the two
maxima (ground size and basis diameter) against every order and
checks the exact recovery criterion on all 512 binary 3 by 3 and
81 ternary 2 by 2 nonbasis matrices. Respectively 128 and 41 give
exact recovery for the displayed basis.
