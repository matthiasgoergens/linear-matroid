# Decide labels from the smaller of several arrival components

[Target pivots](TARGET_PIVOTS.md) use a different reference per label
and charge the rank of a two-sided component at its own cutoff.

Choose a constant number of reference bases, possibly in different
orientations. For a primal reference use minimum weights. For a dual
reference reverse the order and complement its membership decisions.
Each reference gives the [arrival graph](ARRIVAL_SCORES.md). In its
own orientation sweep from dearest to cheapest. Write Sⱼ(x) for the
set of **labels** in x's component just after x arrives in graph j.
An inactive label is absent even if its hub is in the component.

**Theorem.** For every matroid and every fixed strict order we can
compute the exact minimum basis in expected

    O(n + Σₓ log₂ minⱼ |Sⱼ(x)|)

weight comparisons. We need neither the sizes nor a choice of the best
reference for each label. The number of reference graphs is a factor
in the bound. Unweighted computation is free.

There is a stronger adaptive bound. Start with all labels live in U.
At caps k = 2, 4, 16, 256, …, squaring each time, settle simultaneously
all x in U for which

    minⱼ |Sⱼ(x) ∩ U| ≤ k.

Delete them from U and continue. The expected bill is at most a
constant times n plus the sum of |U| log₂ k over the stages. Importantly,
a decision made in one orientation reduces the population counted
in **every** graph, even if the label remains essential to a path.

In particular any fixed cap gives a linear-comparison pass. One can
also keep the cap fixed and repeat while a constant fraction of the
live labels disappears. If this continues to completion the whole
cost is linear. A stall is detectable.

## A membership test that tolerates earlier decisions

Fix one orientation and write G for its greedy answer. Suppose x is
live. Let D contain x and only live labels at least as dear as x.
It suffices that D contain every live outsider y for which G−x+y is
a basis when x wins. Take

    A = (settled winners) ∪ (U − D).

Then x wins exactly when r(A+x) > r(A).

* If x wins, every label of A lies in the closure of G−x. This is
  automatic for other winners. An outsider outside that closure
  would be an exchange partner, which the hypothesis excludes.
  As G−x does not span x, neither does A.
* If x loses, all winners in its fundamental circuit are cheaper.
  Each is either settled or live outside D. Hence A spans x.

Take D = Sⱼ(x) ∩ U. The [exchange path](ARRIVAL_SCORES.md#a-path-with-two-cutoffs)
puts every required partner in Sⱼ(x). All members are at least as
dear as x. This requires no information on exchanges at the unknown
optimum. The same reasoning allows intersecting any number of known
sets D in **one** orientation. The bound above pays for finding
one small set, and does not assume we can find small intersections
of large sets cheaply.

## Retire labels without breaking paths

Initially use the [repeated-key maximum forest](../graphic/LABEL_FILTER.md)
on each arrival graph, in expected O(n) comparisons. The graph
has at most 2n vertices even if its stars have quadratic total size.
At every threshold the forest has exactly the same components as
the original graph. Each edge incident to a label has that label's
weight. Hubs need never be live labels.

Here is a general compression step for an edge-weighted forest F
and terminal set U. Retain connectivity **between terminals** at every
threshold. Identify all terminals and compute a maximum spanning
forest of the resulting multigraph using a fixed edge tie-break.
Pull its edges back to F, contract them there and discard components
without terminals. The result is a forest on U. This is the
[terminal identification trick](../graphic/SPLIT_FOREST.md) with the surviving
edges kept rather than just their names.

To verify the claim, imagine Kruskal going from heavy to light.
In the original forest each accepted edge merges two pieces at most
one of which has a terminal. An edge skipped because of identification
joins two pieces already containing terminals. Its endpoints therefore
have paths to those terminals of weight at least that edge's weight.
Each final contracted piece has exactly one terminal in a tree that
had any. A projected path above a threshold lifts by those paths to
terminals. The reverse implication follows by contraction. Ties
are harmless. In particular every surviving edge has weight at most
the weights of both endpoint labels, although its key may now belong
to a retired label.

Use this first to remove the hubs, then after every stage on the
previously compressed forest. A sparse maximum forest takes expected
linear comparisons in the old vertex count. Projection composes
because it preserves every terminal connectivity relation. Simply
deleting the settled vertices could destroy such relations.

## All small components of one forest

On m live vertices with distinct label weights and possibly tied
edge weights as above, return every component at its own label's
threshold that has at most k vertices, flagging all others as large.
This takes O(m log₂(2+k)) comparisons. The output may be represented
implicitly, and the claim concerns comparisons only.

Root the trees arbitrarily. In postorder remove a vertex as a
separator whenever its remaining subtree has more than k vertices,
returning size zero to its parent. Each separator charges at least
k+1 disjoint vertices. Every remaining block has size at most k.

**Components avoiding separators.** Sort each block by vertex weight.
Locate each internal and boundary edge weight among those weights by
binary search, allowing equality. Now for each vertex in the block,
flood along edges at least as heavy as that vertex, stopping if a
separator is reached. If none is reached this gives the whole answer.
All floods use only the recorded ranks. Even with high degree the
total edge count charged is O(m).

**Components meeting a separator s.** Give each vertex y in its tree
a bottleneck equal to the minimum edge weight on the path from s to y,
with s itself assigned its own weight. List the first k+1 vertices in
nonincreasing bottleneck order, or all if fewer. For each listed x
locate its own weight in this list by binary search. If the prefix
with bottleneck at least that weight contains x and has size ≤ k,
it is exactly the requested component. If the prefix hits k+1, make
no claim even when the last bottleneck ties others. Every small
component meeting s is found this way, since its entire prefix fits.

For all separators together first sort the heaviest min(degree,k+1)
incident edges at each vertex, using selection or a bounded heap.
To list from s, start with s and maintain a maximum heap containing
just the next child of each expanded vertex, skipping the parent.
Its priority is its edge weight capped at the parent's bottleneck.
On a pop offer the next sibling and the first child. The forest
gives unique paths, and all unseen descendants and siblings are
bounded by a pending priority. The truncated lists suffice for k
pops even after skipping a parent. Thus each separator costs
O(k log₂(2+k)) comparisons, with no factor for its degree.

## Accounting and limits

At the start of a stage the compressed forests represent the original
Sⱼ(x) restricted to U. The small-component searches and rank tests
therefore implement exactly the stated rule. At worst the cap reaches
n. A label with original minimum size s pays at most the geometric sum
of log₂ k up to the first cap at least s. This is O(1+log₂ s).

For a simple separation take the uniform matroid of rank n/2, the
first half as reference rows and the other half as columns, with
all rows cheaper. In the primal every column has a singleton arrival,
but every row sees at least half the ground set. The reversed dual
interchanges those cases. Either one-sided size bill is Θ(n log n)
while their pointwise minimum gives linear cost.

Conversely put all columns first in this same example. In each
orientation the first shore to arrive immediately connects through
common hubs. The live arrival sets are nested suffixes, and in the
opposite orientation they are the opposite suffixes. At most 2k
labels disappear per stage until the last. The staged bill can still
be Θ(n log n), even though one median selection solves this matroid.
The theorem does not give a universal linear bound.

## Verification

[ArrivalDecision.lean](../../LinearMatroid/ArrivalDecision.lean) proves
the membership test, its projected form and the reference-window
application from rank axioms. The compression, separator algorithm
and comparison accounting are written proofs.
[Forest tests](../../scripts/check_capped_arrival.py) check single sweeps and
staged removal of whole small components.
[Projection tests](../../scripts/check_projected_arrival.py) check tied bottlenecks,
successive terminal projections, and simultaneous primal and dual
decisions on all four-label matroids, reference bases and orders.
The tests use sorting as a Kruskal oracle.
