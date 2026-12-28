# How much order does a star need?

Take a connected simple graph H on n vertices. Add a hub and
one spoke per vertex. We see the spoke priorities first. Later we see
all exterior (H) priorities and must return a maximum spanning tree.
Break ties by edge label. Charge comparisons, distinguishing comparisons
between two spokes from all others.

[Continuation queries](CONTINUATIONS.md) shows that the internal
questions are maxima on the parts of a connected partition of H.
Here we also pay for discovering what the exterior wants.

## The perfect summary

Let N(H) count the possible elimination trees. Root at the vertex
with the heaviest spoke, remove it, and recurse independently in the
remaining connected components. This is a graph Cartesian tree.
Every connected set stays together until its first member is removed,
so its maximum is its shallowest member. Conversely connected maxima
recover every recursive root. See also [Postnikov, Reiner and Williams, §8](https://arxiv.org/pdf/math/0609184#page=25)
on the corresponding partial orders.

**Proposition.** Perfect preprocessing costs Θ(log N(H)) deterministic
worst-case spoke comparisons, including for dense H. Perfect means
no comparisons between spokes later.

For the lower bound, choose exterior edges of a spanning tree of a
distinguishing set above every spoke and every other exterior edge
below them. All cross comparisons are then fixed. A single transcript
cannot serve two different trees. All trees are attainable by ordering
ancestors first.

[Berendsohn, Theorem 1.2](https://arxiv.org/pdf/2602.15977#page=7)
gives time O(|E(H)| + log N(H)) for unsorted priorities. Here is
how to remove the edge term in our comparison model.

* Every orientation of a fixed spanning tree is attainable and
  recoverable from two-vertex queries, so log₂ N(H) ≥ n−1.
* Sort the k vertices of degree at least three. By
  [Bankevich and Karpov, Theorem 1](https://arxiv.org/pdf/1111.3266#page=2)
  there is a spanning tree with Ω(k) leaves. Removing these leaves
  first in any order keeps the rest connected and records the order
  on a single branch (handle n ≤ 2 directly). Thus the sort costs
  O(log N(H)).
* Keep every edge touching a vertex of degree at most two. Among
  the other edges keep a minimum spanning forest using the **larger**
  endpoint priority as edge cost. These costs can be ordered for
  free from the sort. Every omitted edge has a replacement path
  whose vertices have priority at most the larger endpoint priority.
  Hence every sublevel graph has unchanged components. Removing
  vertices from largest to smallest yields the same elimination tree.
* The retained graph J has O(n) edges. For each fixed J, its connected
  queries are a subset of those for H, so N(J) ≤ N(H), even though
  the choice of J depended on priorities. Apply Berendsohn to J.

## Paying for the exterior

First take a maximum spanning forest of the exterior alone. Every
omitted edge is last on a cycle and stays dispensable. This takes
linear comparisons by [Khanna, Putterman and Song, Theorem 1.1](https://arxiv.org/pdf/2611.31187)
or expected linear comparisons by randomized MST. When H is a tree
this step is free.

Run Borůvka rounds. Every current cluster other than the hub cluster
is connected in H. For each such cluster take its best spoke from
the summary and compare it against its best outgoing exterior edge,
if any. Contract all chosen edges. The cut property puts them
all in the unique optimum. The hub cluster need never make a choice.

Keep only the best exterior edge to the hub per cluster. Discarding
a parallel loser is permanent. Edges between nonhub clusters are
still a forest, since each such cluster contracted a subtree. With
s nonhub clusters there are at most s−1 intercluster forest edges,
and the next round has at most s/2 nonhub clusters. Scan incident
edges with at most 2(s−1) comparisons against current exterior
winners, then use at most s cross comparisons. Each comparison
reducing parallel exterior edges discards a distinct forest edge.
Thus fewer than 7n comparisons suffice after forest construction.
**No two spokes are compared after preprocessing.** Missing spokes
can use distinct dummy priorities below all real ones if the
augmented graph remains connected.

## Deferring comparisons

Partition the vertices into w colours. For each colour make its
*torso*, joining vertices connected by a path whose internal vertices
are outside that colour. A connected set intersects each colour in a
connected set of its torso whenever the intersection is nonempty
(shortcut the intervening paths). Build one Cartesian tree per torso.
A single connected query now costs at most w−1 further comparisons.
For a partition the cost is at most the number of nonempty
part-colour intersections minus the number of parts. Borůvka
can use these summaries round by round, with linear total
comparisons after preprocessing. The w−1 bound alone is per query.

## A tight tradeoff for spiders, including discovery of the query

Let H consist of a centre and d arms of m vertices each, N = dm,
m ≥ 2. Allow at most w−1 spoke comparisons **over the entire
continuation**, 1 ≤ w ≤ d. The optimal deterministic worst-case
preprocessing cost is

    Θ(N (1 + log₂(d/w))).

Group arms as evenly as possible into w groups. For each arm build
its interval maximum Cartesian tree in linear comparisons (the
monotone stack pops each vertex at most once). From the centre
outward collect the successive prefix records. Merge the increasing
record lists within each group, including the centre as a singleton
in the first group. Balanced merging meets the stated bound.

Here is why one final tournament suffices, even with arbitrary
interleaving of exterior and spoke priorities. Regard each arm with
its spokes and exterior edges as a two-terminal graph between centre
and hub. Separately compute its maximum tree L and its maximum tree
Q after identifying the terminals. Use the preceding Borůvka algorithm
on both. In L the centre has no spoke and the exterior is a path.
In Q the first exterior edge has become an extra edge to the hub.
All required spoke queries are intervals. These computations cost
O(N) comparisons altogether and use no further spoke comparisons.

Q is L minus the weakest edge of its terminal path. Indeed adding
an infinitely heavy terminal edge evicts that edge by the cycle
rule, then contracting the new edge gives Q. If the difference
edge is a spoke, it ends the prefix traversed by the terminal path
and is the heaviest spoke in that prefix. A heavier earlier spoke
would improve L by replacing it. Thus every spoke candidate is
in the merged records.

A spanning tree connects the terminals through exactly one arm
or through the centre spoke. Every other arm forms a forest with
one component at each terminal. Take all Q sets and the best of
the difference edges and centre spoke. Reduce exterior candidates
separately, use the records to find each group's best spoke for
free, and compare the group winners in at most w−1 comparisons.
One cross comparison suffices at the end if both kinds occur.

For the lower bound an all-high exterior leaves precisely the largest
spoke. This requires N comparisons altogether, hence Ω(N) in
preprocessing. For the entropy term restrict inputs to a smallest
centre and strictly increasing priorities out each arm. At a
preprocessing leaf add these promises to the transcript poset.
An antichain contains at most one vertex per arm. Request the union
of their prefixes with the centre by putting exactly those prefix
edges above all spokes. Its winner is the maximum of the antichain.
The antichain can be made consecutive in arbitrary order by placing
all strict predecessors first and all remaining vertices last.
Thus even auxiliary comparisons cannot avoid the usual maximum
lower bound. The width is at most w.

Peeling a maximal element gives at most w choices at every step, so
a leaf covers at most w^N interleavings. There are N!/(m!)^d inputs.
Using N! ≥ (N/e)^N gives at least N log₂(d/w) − N log₂ e bits.
Together the bounds prove the claim.

[scripts/check_spokes.py](../../scripts/check_spokes.py) tests the perfect-summary continuation
against Kruskal, with reference routines for the two preprocessing
steps. The spider tradeoff is a written proof.
