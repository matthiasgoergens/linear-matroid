# Recomputing the optima after deleting exceptions

[Where new exchanges can appear](TWO_HOP.md) locates both
endpoints within two directed steps of a small set in the old
graphs. This gives linear matching loss for bounded full degrees
and bounded surviving component size on one side.

[Testing entire rows in disjoint windows](ROW_WINDOW.md) gives
linear matching loss for a bounded number of passes, with arbitrary
row sizes and a separate penalty for misplaced labels.

Take any two orders P,Q and their greedy bases G,H. Contract common
winners and delete common losers as in [dot matching](DOT_CELLS.md).
We now have complementary bases of size d. Remove k labels Z from
the two reversed exchange graphs. Call the surviving components at
G rows and those at H columns. We seek disjoint inversions within
row-column intersections. All paths in these components avoid Z.

**Recompute both optima on the ordinary restriction to the survivors.**
Contract their common winners. For each of the two new reversed graphs
mark any component crossing the corresponding old partition. Write
g = |G ∩ Z| and h = |H ∩ Z|.

* At most **4g** new components cross rows and at most **4h** cross
  columns. No bound on the degrees, number of runs, or component sizes
  is needed.
* On each shore, the endpoints of all crossing edges lie in the union
  of neighbourhoods of at most 4g vertices on the opposite shore
  (4h for columns). The neighbourhoods use only reversed exchanges
  in the new graph.
* If the new components have at most b labels each, at least
  **d − k − 2bk** pairs survive in both old partitions. The general
  bound charges half the total size of the marked components, counted
  separately for the two graphs, in place of 2bk.

There is a **one-sided variant**. Fix Z according to G instead, and
recompute just the Q optimum. Contract common winners and delete
common losers. The first graph now respects rows automatically.
At most **4k** components of the new second graph cross columns,
with the same neighbourhood conclusion. Thus it suffices that *one*
recomputed graph has small components. Either order can go first.

These are structural statements about two possible worlds. The new
components are measured after reoptimisation. A size bound for the
old components alone does not supply the hypothesis.

## A comparison of two supports

Here is the common argument for the second graph. Write U for the
survivors, X = G − Z, Y = H − Z and J = H ∩ Z. The old second
matroid on U contracts J, deleting the rest of Z. Its Q basis is Y.
For the new calculation contract F ⊆ Z and delete Z − F. Write Y'
for its Q basis, T = Y − Y'. Consider only edges of the new reversed
graph with endpoints

    x ∈ X − Y',   y ∈ Y ∩ Y'.

An edge means y is in the new fundamental support of x and x precedes
y in P. Call it crossing if the endpoints belong to different old
columns. The old support cannot contain y in that case.

**Ordered test.** List crossing edges (xᵢ,yᵢ) by increasing P(xᵢ),
without repeating either endpoint. Require only that for i < j the
new reversed graph has no edge xᵢ yⱼ. Then the list has length at most

    4 r(J ∪ T).

Colour old columns independently red or blue. Keep edges with red x
and blue y, preserving order. Each survives with probability a quarter.
In the retained list the new support of xᵢ needs yᵢ but no later yⱼ,
since P(xᵢ) < P(xⱼ) < P(yⱼ). The old support needs neither yᵢ nor
any later yⱼ. Such an incidence would reverse and connect red to blue.

Start a scan with the unselected members of Y', then take the selected
xᵢ,yᵢ alternately. With F contracted each xᵢ wins. Immediately after
its yᵢ the prefix spans exactly the flat of the basis labels seen so
far, restoring the invariant. Without any contractions xᵢ therefore
also wins. With J ∪ T contracted each xᵢ loses, since its entire old
support is already present or contracted. Thus every retained edge
decreases

    r(S ∪ J ∪ T) − r(S)

by one as the scanned prefix S grows. This nonnegative quantity never
increases and starts at most r(J ∪ T). Average over colours. This
extends the [triangular test](TRIANGULAR_TEST.md) to different bases.
Only a single direction of unwanted edges has to be absent.

One crossing edge per distinct component satisfies the ordered test.
For the neighbourhood statement, process x in increasing P order.
If a crossing neighbour y is still uncovered, select that edge and
cover **all** new reversed neighbours of x. Later selected y labels
cannot be neighbours of earlier selected x labels. This covers all
crossing y endpoints. To cover the x endpoints, process y in decreasing
P order, selecting an uncovered crossing neighbour x and covering
all neighbours of y. For any two selected edges, the later chosen x
has no reversed edge to the earlier chosen y. List the selected
edges in reverse selection order, i.e. increasing P(y). Again xᵢ yⱼ
is absent for i < j, and P(xᵢ) < P(yᵢ) < P(yⱼ) gives exactly the
inequality needed in the rank proof.

## Applying the test

On the ordinary restriction, each surviving original winner stays
a winner by diminishing returns. Thus T is empty. The two new bases
cover U and their common winners disappear on contraction. The
remaining second basis lies in Y and its outsiders in X. Contraction
of common winners induces the fundamental graphs on the remaining
labels. Every crossing edge therefore qualifies for the test with
budget r(J) = h. Interchange P and Q for the row bound.

The two new bases have distance |U| − r(U) ≥ d−k. Apply the
[dot matching theorem](DOT_CELLS.md) on the common minor. Discard
dots in marked components of either graph. Each component consists
of whole pairs, so its cost is exactly half its size before accounting
for overlap. Unmarked components give paths in the original surviving
graphs by membership in one old row or column. The new paths themselves
need not be old paths.

For the one-sided version take F = G ∩ Z. The P basis is X and the
first graph is induced. At most g labels of Y are missing from Y'.
Indeed Y survives deletion of J from the original Q winners, and
moving the g labels of F to the front displaces at most g winners.
Thus |T| ≤ g and r(J ∪ T) ≤ h+g. After contracting common winners
and deleting common losers the distance is |Y|−|T| ≥ d−k. The
remaining labels are precisely X − Y' and Y ∩ Y'. Apply the ordered
test and the same dot argument.

## Verification scope

[Refit.lean](../../LinearMatroid/Refit.lean) constructs the triangular scan
from the three prefix rank conditions on selected sublists. It proves
the exact colouring identity and the list bound from the scans and
the original rank axioms. The support interpretation, neighbourhood
selection and matching deductions are written proofs. The underlying
walk theorem is [formalised separately](../../LinearMatroid/DotCells.lean).

[Executable checks](../../experiments/refit.py) exercise both neighbourhood
scans on 3,000 seeded binary instances of ranks 4 through 14, for the
restriction and both one-sided fixings. In 1,526 instances restriction
introduced new winners in both orders. These checks exercise the graph
construction and ordered tests, without testing an optimiser.
