# Any graph can occur among a specified set of possible exchange partners

**Theorem.** Every simple graph H on k ≥ 1 vertices occurs as an
induced subgraph of a [possible-exchange graph](../exchanges/SWAP_COMPONENTS.md)
on fewer than 4k labels. The matroid can be graphic on a simple planar
graph. The comparison order has height at most two, and all k target
labels are incomparable even to every auxiliary label.

This limits attempts to put a hereditary graph restriction on the
possible exchanges. It gives no comparison lower bound. In particular,
the [connected neighbourhood theorem](../exchanges/SWAP_LINK.md) applies to the
whole graph, where auxiliary labels may connect the target neighbours.

## Construction

Cover the nonedges of H by t complete bipartite graphs with sides
L_j and R_j. Each such pair of sides is disjoint, and every pair
across the sides is a nonedge. We can take t ≤ k−1 by using for
each vertex its star of nonedges to later vertices, skipping empty
stars.

Use a graph with hubs a and z, one vertex v_i per target and one
vertex f_j per bipartite graph. Join every other vertex to both hubs,
giving the planar graph K_{2,k+t}. Its edges are the matroid labels.

* The target is a–v_i and its gate is z–v_i.
* Require a–f_j before every gate indexed by L_j.
* Require z–f_j before every gate indexed by R_j.

These are all the comparisons. The ground size is 2(k+t).

## Why it works

Two targets can exchange if some legal earlier prefix turns them into
parallel nonloops after contraction. This requires both gates. Without
its gate a target's endpoint v_i is still isolated.

For a nonedge, one bipartite graph puts the targets on opposite sides.
Any ideal containing both gates also contains the two edges through
the corresponding f_j. Thus the hubs are connected, making both
targets loops.

For an edge, take just the two gates and all their required earlier
labels. This is an ideal and contains at most one edge through each
f_j. The hubs stay disconnected, while both v_i are connected to z.
The targets are now parallel nonloops. They are both available since
they have no predecessors.

For example, take H to be a star. Assign distinct binary words to the
leaves and use a bipartite graph for each bit separating the leaves
by its value. The centre belongs to neither side of any pair. With
just ceil(log₂(number of leaves)) auxiliary vertices f_j, one target
can have arbitrarily many mutually nonadjacent target neighbours
with no known comparisons between them.

## Optional two-basis version

Pad to at least two f vertices, then add unconstrained edges a–z and
f₁–f₂. The proof above still works. The new edges can be omitted from
every positive witness and cannot undo the connections for a nonedge.
Draw the two paths through f₁ and f₂ consecutively in the planar
embedding, add f₁–f₂ in their common face and a–z in another face.

One spanning tree uses a–z and every edge from a to a non-hub vertex,
replacing a–f₁ by z–f₁. The remaining edges form another spanning
tree. This version uses 2(k+max(t,2))+2 labels.

[The checker](../../scripts/check_induced_graph.py) enumerates all ideals for every
graph on up to four targets in the basic construction and up to three
in the two-tree version. It also checks witnesses on larger examples.
Run `python3 -B scripts/check_induced_graph.py`.
