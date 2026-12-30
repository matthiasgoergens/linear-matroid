# The possible partners of a label form a connected graph

[Covering signed changes](../general/CHANGE_COVER.md) reduces two greedy runs to comparisons within a cover of size m and at most 2m final comparisons to outside labels.

[Connected antichains](CONNECTED_ANTICHAIN.md) separate overlapping groups by certifying the cheapest label of a maximal simultaneous competition.

[Sorting a separator](SWAP_SHORE.md) splits the possible-exchange
graph without comparing across the cut. Summable separator costs
give deterministic linear comparisons. Hitting every triple that
can change an exchange partner leaves a matching.

Fix a matroid, a comparison transcript P and a label x. Let G be the
[possible-exchange graph](SWAP_COMPONENTS.md). Its neighbours of x
are the possible partners of x. Break weight ties consistently.

**Theorem.** The graph induced on the partners of x is connected
whenever nonempty. In particular a triangle-free G is a matching
plus isolated vertices. Even locally, an edge in no triangle is a
whole two-vertex component.

Thus if the remaining labels form two known chains, every unresolved
decision is a disjoint duel. Compare exactly these pairs in one
round, even if some cross-chain comparisons have already been made.
The same conclusion holds with no chain cover as long as G has no
triangle. By the fixed-round theorem every such pair is necessary
in a fixed final round.

## Following one rank increment

Write d(S) = r(S+x) − r(S). Consider prefixes S where x is available.
They form the interval of ideals from all strict predecessors of x
to all labels except x and its successors. Walk from bottom to top
by adding one label at a time. The bit d is nonincreasing. If x has
any partner, every walk changes the bit exactly once. The possible
labels at this step are **exactly** its partners. Indeed, a drop
across y is precisely the strict submodular square for x,y, and
any witness square can be put on a walk.

Colour partners arbitrarily in two colours subject to adjacent
partners having the same colour. Consider consecutive available y,z
that can trade places on a walk. If the dropping label changes, d
starts at one and ends at zero. Its two intermediate values must
agree, since otherwise the same label causes the drop in either order.

* If both intermediate values are zero, y and z are each parallel
  to x over the starting ideal. They are partners of each other.
* If both are one, y and z together span x and neither does alone.
  They are partners of each other after adding x to the starting
  ideal. This is the three-element circuit case.

In both cases the colour stays the same. Adjacent incomparable swaps
connect all walks, by moving the desired next label left one position
at a time. Hence all partners have the same colour under every such
colouring. This proves connectivity. In fact only edges coming from
the two three-label configurations above are needed in the link.

[SwapLink.lean](../../LinearMatroid/SwapLink.lean) proves connectivity and
the matching consequence from the rank axioms and a supplied reverse
linear extension. It defines the colour using one canonical walk,
proves its update under any legal last step, then shows every witness
has the colour at the top of the interval. The theorem uses all
edges in the induced neighbourhood. [scripts/check_link.py](../../scripts/check_link.py)
also tests random binary matroids.

## One-label decision trees

The tree-depth of a graph is zero for the empty graph, the maximum
over components for a disconnected graph, and one plus the minimum
tree-depth after deleting a vertex for a nonempty connected graph.

**Corollary.** Deciding x takes at most the tree-depth of its
induced neighbourhood in comparisons, all involving x. Choose the
minimising vertex y, compare x and y, and recompute the graph.
The new partners exclude y and form a subset of the old partners.
Since the new link is connected, all survivors lie in a single
component after deletion. Recurse there, skipping vertices that
have disappeared. When no partner remains the decision is fixed.
All graph searches are free. A path of t partners therefore costs
at most ceil(log₂(t+1)) comparisons. A star costs at most two.

Recomputing possible partners matters. Merely removing the labels
comparable to y from the old link can leave a disconnected graph,
as the five-column example in the checker shows.

This gives a preparation criterion for the main problem. It suffices
to expose a constant fraction of labels whose links have bounded
average tree-depth in expected linear comparisons on each minor.
Solve those labels, contract the winners and delete the losers.
Earlier answers only shrink the later graphs, and the instance sizes
decrease geometrically. A general procedure for the preparation
is still missing.

[Simultaneous circuits](../boundaries/CLIQUE_PEEL.md#charging-a-single-simultaneous-circuit)
can give linear complexity even when the links are complete graphs.
