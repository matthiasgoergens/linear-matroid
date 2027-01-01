# Which pairs can still change the optimum?

[Oriented row covers](ORIENTED_ROWS.md) give a linear comparison bound if every induced subgraph has linear cover size.

[Locally sorted neighbourhoods](LOCAL_ROWS.md) suffice for deterministic linear comparisons when their widths are bounded.

[Direct exchanges](DIRECT_EXCHANGE.md) show that every changed
winner has an oppositely changed neighbour. Membership bits on
any exchange cover determine the entire optimal basis.

[Sorting a separator](SWAP_SHORE.md) splits the possible-exchange
graph without comparing across the cut. Summable separator costs
give deterministic linear comparisons. Hitting every triple that
can change an exchange partner leaves a matching.

[Queries between two bases](../boundaries/GAP_QUERIES.md) characterise fixed
comparisons for an intermediate set and reduce both endpoints to
disjoint problems whose ranks sum to the gap.

**[Unordered batch insertion](../boundaries/CIRCUIT_BIRTH.md).** Given the optimum
on U, one summary answers all keep, contract and delete choices on C.
Its expected comparison cost is linear when components on C stay
bounded along the actual U prefixes. [Arbitrary induced graphs](../boundaries/INDUCED_GRAPH.md)
can arise among untouched labels even in planar graphic matroids.

[Standalone paper](../../paper/components.pdf) · [LaTeX source](../../paper/components.tex)

Suppose we know a matroid M and some comparisons P, closed under
transitivity. We minimise in an unknown strict order extending P.
No candidate basis is supplied or needed. All unweighted computation
is free, including enumerating ideals of P. Two conclusions follow.

* The pairs whose adjacent swap can change the answer are exactly the
  comparisons required in a single fixed final round.
* The connected components of this graph support **ordinary matroids**
  that can be optimised independently. They give the finest partition
  for which the answer on each part depends only on its internal order.

The second statement allows an adaptive solver inside each component.
It does not require solving the original problem, guessing a basis on the
outside, or even comparing weights across components. There is no claim
that doing so is always the cheapest adaptive strategy.

## The graph

An ideal S is a possible cheaper prefix. Say x is available if it is
outside S and all its P-predecessors belong to S. For distinct x,y
draw an undirected edge if, for some ideal S with both available,

    r(S+x) = r(S+y) = r(S+x+y) = r(S)+1.

Thus x and y become parallel nonloops after contracting S. Equivalently
the submodular inequality on this square is strict. All tests are
unweighted. At the empty transcript this recovers cliques on the
matroid components. Indeed any circuit containing both gives a witness
by contracting the rest of the circuit, and an exchange witness gives
a circuit through the pair.

This differs from the [exchange graph of a given basis](../projections/MATCHED_CUT.md).
Here the prefix can be different for each pair. As comparisons arrive,
the graph can only lose edges.

## Exact final round

**Necessity.** Order an ideal witnessing an edge first, then x,y, then
the rest, respecting P. Swapping x and y gives another legal order.
Only their comparison differs, and greedy changes from selecting one
to selecting the other. A fixed set of remaining comparisons must
contain this pair. Even to answer just x, all edges incident to x
are necessary in a fixed round.

**Sufficiency.** Take any two possible prefixes A,J immediately before x
which agree on which neighbours of x are present. Strip A down to
its intersection with J by removing maximal elements of A outside J.
Such an element y is maximal in A since J is an ideal. It cannot be
a required predecessor of x. Thus x,y are both available just after
removing y, and the square has equality because y is not a neighbour.
The rank increment of x is unchanged. Do the same on J. The decisions
therefore agree.

For any requested subset, query exactly the edges incident to at least
one requested label. Pick any consistent extension and run greedy for
free. This also proves that isolated vertices are exactly the fixed
memberships. For adaptive comparisons the necessity argument is about
a pair of inputs, not a lower bound of one query per edge on one input.
For example rank one starts with a clique but minimum takes n−1 queries.

[SwapQueries.lean](../../LinearMatroid/SwapQueries.lean) proves both the
indistinguishable pair of inputs and sufficiency for an individual label
over all compatible injective natural-number orders. Its finite order
witnesses may be any reverse linear extension and any bounded numbering
respecting P. They require no access to the actual unknown extension.

## Turning a component into a matroid

Choose a union C of components. For an ideal I, scan I in any linear
extension and let f(I) count the greedy winners belonging to C.

**Why f is well-defined.** When x and y are simultaneously available,
the contributions to this count agree in either order. If both belong
to C they telescope to a rank difference. If both are outside C the
contribution is zero. For a mixed pair the square has equality.
Moving a proposed last element to the end by adjacent swaps therefore
preserves the count. In particular for every available x,

    f(I+x) − f(I) = 1[x in C] · (r(I+x) − r(I)).

Use just one fixed extension to compute f on all ideals.

The increments are nonnegative, at most one inside C and zero outside.
They have diminishing returns. Consequently for ideals I,J,

    f(I ∪ J) + f(I ∩ J) ≤ f(I) + f(J),
    f(I) ≤ f(J) + |(I ∩ C) − J|.

For the first inequality add I − J in the same legal order starting
from I ∩ J and from J. The second follows by counting these steps.
In particular f depends only on the projection of I to C.

**Rank formula.** For any A, even when it is not an ideal, set

    r_C(A) = min over ideals J of P [ f(J) + |(A ∩ C) − J| ].

This agrees with f at every ideal by the second inequality, ignores
labels outside C and starts at zero. Adding an element increases the
minimum by zero or one. For submodularity take minimisers I,J at A,D.
Use I ∪ J and I ∩ J as witnesses at A ∪ D and A ∩ D. The f terms
are bounded above by submodularity on ideals and the two uncovered
counts by the corresponding inequality for each element separately.
Thus this is a matroid rank, with loops outside C.

Every true prefix is an ideal. At a label x in C, the local prefix is
the intersection of that prefix with C, so the formula for increments
gives exactly the original decision. Solve one such matroid per component
and take the union. Any finer partition separating the endpoints of
an edge fails on the adjacent-swap witnesses, whose internal orders
in all parts are identical. Equivalently, one can replace M by the
direct sum of these factors without changing greedy on any allowed order.
Arbitrary combinations of separately chosen hypothetical orders on
the parts need not be jointly feasible. Only the actual order matters.

[SwapComponents.decompose](../../LinearMatroid/SwapComponents.lean) constructs
the ranks in Lean and proves the local test equivalence at every possible
next step for any mask with no crossing edge. It uses the independently
proved [ideal extension lemma](../../LinearMatroid/IdealExtension.lean).
Connected components instantiate the no-crossing hypothesis. The code
is a proof in the rank model, with no polynomial-time construction claim.
The factor need not inherit a promised representation of the input.

## Why freezing a convenient outside answer can fail

Use binary columns x = 01, b = 10, y = d = 11. Know b < y and x < d.
The components are {x,y} and {b,d}. The order x,d,b,y chooses x,d.
If we freeze d while solving the first component, y becomes a loop.
But the order b,y,x,d chooses b,y. The correct first factor instead
has rank one with both x and y available. In fact comparing just x
against y and b against d suffices. The four possible combinations
of local choices include {y,d}, which cannot occur in a joint order.

[scripts/check_exchange_components.py](../../scripts/check_exchange_components.py) checks
all greedy transitions along the ideal lattice on this example,
staircases and random small binary instances. It also tests when the
simple freezing shortcut disagrees with the projected counts.

## How to use two opposite drains

Run a min-drain and a fresh max-drain on the same m labels. Write a_x
and b_x for the one-based first-report times. The true increasing rank
lies in [a_x, m+1−b_x]. Let e,f bound the outstanding excesses. The
[Lean area theorem](../../LinearMatroid/ReportArea.lean) proves the sum of
interval widths equals the sum of the two excess areas and is at most
m(e+f). This uses no lifetime bound on corruption.

There is also a pointwise version. At the cut immediately after rank i
the labels whose intervals straddle the cut are precisely those reported
on both sides by steps i and m−i respectively. Those two report sets
cover the ground set. Their intersection size is therefore **exactly**
the sum of the two current excesses. At a single rank point i the number
of closed intervals containing it is at most 1+e+f by the same argument
using steps i and m+1−i.

For any collection of overlapping local drains, put x before y whenever
their intervals in a common drain are disjoint and ordered. Close these
facts and any retained comparisons under transitivity. Build the graph
above. This is sound even for adaptive choices of blocks. It may lose
information because a general report transcript can constrain more than
pairwise order. The necessity and finest-partition statements apply to
the resulting partial-order problem, not to extra information discarded.

With a global pair of drains every edge joins intersecting intervals.
Sorting by right endpoints for free, each label has at most e+f later
neighbours since their intervals contain its right endpoint. Hence
m(e+f) comparisons always suffice in one additional batch. This bound
alone is weak when e,f are constant fractions of m. The graph can be
much sparser than the interval overlap bound suggests.

## How to recognise progress

On the [paired staircase](../heaps/DRAIN_GREEDY.md) with each pair reported
together and separated from other levels in both directions, every
label remains ambiguous. Nevertheless the graph is a matching. Its m/2
edges are exactly the optimal fixed second round. One can therefore
measure progress even when counting forced labels shows none.

For any history one may pay the smaller of the edge count and a sorting
bound separately in every component, or hand a large component to
another adaptive rule.

## Bounded-degree preparation conjecture

[The round lower bound](../lower-bounds/BATCH_BARRIER.md) shows that any such preparation
requires unbounded adaptivity, even for binary matroids supplied as two bases.

**For every matroid, using expected O(n) weight comparisons, reduce a
constant fraction of the vertices of its possible-exchange graph to
bounded degree.**

More precisely, there are absolute constants c, δ > 0 and an integer
d ≥ 0 such that for every known n-element matroid and every fixed strict
weight order, an adaptive randomised procedure terminates almost surely
after at most cn comparisons in expectation. On termination at least δn
labels have degree at most d in the graph defined by the comparisons
made so far. The expectation is over the procedure's coins. The labels
may depend on the transcript. An already isolated label counts.
Unweighted computation, including constructing the graph, is free.

**Why this solves the main problem.** Query every edge incident to
the low-degree labels, at most dn further comparisons. The [fixed-round
theorem](#exact-final-round) settles all their memberships. Contract the
winners and delete the losers in the original matroid. Start afresh on
the residual minor of size at most (1−δ)n. Summing the geometric series
gives at most (c+d)n/δ expected comparisons. This is a
[Borůvka step](../projections/PARTIAL_STEP.md) even when the graph stays connected.

It even suffices that the **expected number** of low-degree labels is at
least δn on each fixed input. Conditional on the history, use fresh coins
and apply that guarantee to the current minor. The expected remaining
size after t rounds is at most n(1−δ)^t, so termination is almost sure
and the same cost bound holds, even if some rounds make no progress.

**Status.** Open for arbitrary matroids. With unrestricted preparation
this is equivalent to expected linear-comparison optimisation. Conversely,
an exact Las Vegas solver leaves every vertex isolated, since two orders
consistent with its finished comparison transcript must give the same
answer. The attraction of the conjecture is that a construction can
stop much earlier. On the paired staircase every vertex can have degree
one while no membership is fixed.

For a fixed family of residual instances this target is equivalent up
to constants to the existence of a linear-size final batch settling a
prespecified constant fraction after the preparation. Necessity follows
by counting endpoints of the necessary incident edges. If cn queries
suffice for δn prescribed labels, at least half those labels have degree
at most 4c/δ. The prescribed set can depend on the history before the
final batch. The characterisation does not cover choosing the set after
seeing the batch results.

An open design problem is how to choose a cheap collection of local
comparisons or opposing drains that creates many low-degree labels, or
reveals a profitable weight cut when the graph stays
dense. No such universal preparation is established here.


## From ranks to the finest partition

[SwapFactors.lean](../../LinearMatroid/SwapFactors.lean) now connects the rank
construction to connected components. The theorem `factor_iff` allows
any partition encoded by a colour map. The theorem `finest` constructs
local ranks for the connectivity classes and proves that even arbitrary
local decision rules cannot split them.

The extension formula is classical, see McDiarmid (1973) and Oxley,
*Matroid Theory*, second edition, Proposition 11.1.11. For comparison
with [Srinivasan's ordered decomposition](https://www.math.iitb.ac.in/~mks/notes/ccom.pdf),
[SwapSeparator.lean](../../LinearMatroid/SwapSeparator.lean) proves that an ideal
is modular against all ideals exactly when no swap edge crosses it.
Section 4 of the paper derives the strongly connected component
description and separates the two partitions on wheels.
[Wheel checks](../../scripts/check_swap_wheels.py) exercise the ideal lattice and
all remaining pair orientations through seven spokes. The wheel family,
the graph interpretation of modular separators and the bounded
branch-width preparation in Section 5 have written proofs.

[Connected neighbourhoods](SWAP_LINK.md) give a matching theorem
and a tree-depth bound for deciding one label.
