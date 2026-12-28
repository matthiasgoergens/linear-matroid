# Two spanning forests find the splitting columns

**Update.** [Sampling labels](LABEL_FILTER.md) improves the forest
cost to expected O(n+v) comparisons for n labels and v vertices.
[Short path certificates](../projections/PATH_WITNESS.md) limit graphs chosen
after comparison batches.

On the [balanced tree](../projections/ROW_STARS.md), even an ideal one-row sample
exposes only logarithmically many winners. We can find **the entire
union of pair answers** in linear comparisons for every priority order
on that example. The same approach tolerates overlaps between splits.
The reference basis can stay fixed.

## A graph with repeated labels

Take an undirected graph with some vertices marked as terminals.
Every edge carries a column label. Several edges may share one label.
In cheap-first order delete all edges of each label at once. Report
the label if this strictly refines the partition of terminals into
connected components. Splitting off a component without terminals
does nothing.

**Two maximum spanning forests suffice.** In the second graph identify
all terminals to a single vertex. Use the same tie-breaking on edge
identities for both forests. Keep the labels of edges in the first
forest but absent from the second. Take the edge difference **before**
projecting to labels.

To prove it run Kruskal from most expensive to cheapest. Just before
an edge uv, the second connectivity relation is the first with all
components meeting terminals joined. Thus the ordinary run takes uv
and the second skips it precisely when u and v lie in different
components both meeting terminals. This is exactly a merge of terminal
classes. Within a block of repeated labels any such merge persists
through the block. Reverse the process to get the deletion rule.

For e edges this takes O(e) expected comparisons by
[Karger, Klein and Tarjan](https://doi.org/10.1145/201019.201022)
with priorities reversed. Edge comparisons need at most one column
comparison each. Kruskal describes the output without imposing any
requirement to sort the edges.

## Realising a table

First take a binary table. Discard constant columns. Treat a column
and its complement as the same unordered split of the rows. For each
distinct split keep its cheapest column. Two splits **cross** if all
four combinations occur. Write J for the crossing graph, with one
vertex per distinct split.

Use the [Buneman graph](https://link.springer.com/article/10.1007/s00373-023-02660-w)
of the splits. Each vertex chooses one side of each split so that
every two chosen sides intersect. Join choices differing in one place
by an edge labelled with that split's cheapest column. The terminal
for each row chooses the sides containing it. Duplicate rows can
share a terminal.

After deleting edges for any subset P of splits, two terminals are
connected exactly when they agree on P. A walk cannot change a deleted
coordinate. Conversely, from row x to row y, process the sides
containing x in increasing cardinality, changing each choice to y's
choice. At an intermediate step the only possible conflict is between
a processed y-side and an unprocessed x-side. Disjointness would put
the latter inside the former split's x-side, strictly since duplicate
splits were merged. It would have been processed first. This walk
changes only coordinates on which the rows differ.

Thus the graph reports the [union of first differences](../projections/ROW_SPLIT.md).
For arbitrary symbols replace a column by the binary indicators of
its nonempty symbol classes, giving them all its priority. A column
is useful iff some indicator is useful in any fixed order within its
block. Across columns use a [shared minima batch](../../THEORY.md#verification-and-sampling)
to find the cheapest source per distinct binary split. Empty tables
need no work.

## Exactly how many edges?

Fix a root row and call the side of a split excluding it the away
side. A vertex is determined by the family of away sides it chooses.
This family must be upward closed under inclusion and pairwise
intersecting. These conditions suffice too. Two chosen root sides
meet at the root, and a chosen away side disjoint from a chosen root
side would violate upward closure.

The minimal members form a clique of J. Indeed they intersect, neither
contains the other and the root lies outside both. Conversely the
upward closure of any clique gives a vertex, with the empty clique
allowed. Each edge is counted once by removing a minimal member
from the larger family. Hence

    vertices = number of cliques including the empty clique,
    e = sum of clique sizes.

Suppose J is d-degenerate, so an ordering exists with at most d later
neighbours per vertex. Charge every nonempty clique to its first
vertex. For u distinct splits there are at most 1 + u 2^d vertices
and at most (d+1) u 2^d edges. For m columns the expected cost is

    O(m + (d+1) u 2^d).

This is linear for fixed d and bounded alphabets, and also for fixed
d with u = O(m + number of rows). Only comparisons are charged.
In the balanced example the right-child supports are laminar, the
identity columns are singletons, and adding the zero row makes the
constant support their common superset. No two splits cross. The
[Littlestone dimension](../projections/TABLE_ROUNDS.md) can still be arbitrarily
large since the internal tests successively distinguish both children.

## From a union to guaranteed progress on an arbitrary matroid

The crossing graph also bounds the **number of answers from below**.
If the table distinguishes r rows, and s binary splits actually
refine the partition, those s suffice to distinguish the r rows.
Skipping ineffective tests never changes a class. Restricting J to
the s splits preserves degeneracy, so r ≤ 1 + s 2^d.

Apply the [two-row reduction](../projections/ROW_SPLIT.md#from-projections-to-one-table)
to a rank-q matroid and basis B. To keep all original labels eligible,
give each basis label a parallel outside copy with its priority.
Use the outside columns and translate back afterwards. This implements
contraction of the other rows without further restrictions, since
their copies become loops. Every singleton and pair winner is a
global winner by the [rank test](../projections/ROW_STARS.md). Every row has a
nominee and every pair projection has rank two. Rows with different
nominees are distinguished by the extra initial group column.
Within a group every pair differs somewhere since the second winner
exists.

Suppose ordinary columns each have at most b symbols. The group
column can have g ≤ q symbols. Include its indicator splits in J.
Keep all g group indicators and the s useful ordinary indicators.
If W denotes the distinct certified winners including the g nominees,

    q ≤ 1 + (g+s) 2^d,     |W| ≥ max(g, s/b).

Thus |W| ≥ (q−1)/((b+1) 2^d). A single row yields one winner. In
binary representations use the q rows including the identity columns
and a zero row directly, giving at least q/2^d winners.

This is a sufficient condition for linear comparisons on arbitrary
matroids. On every residual instance choose in O(n) expected comparisons
a polarity of rank Ω(n) and a basis whose table has bounded b,d.
Contract the winners in that polarity and repeat. Expected local costs
sum geometrically. We have no universal choice meeting this condition.

## A limit even for randomised partial reporting

Suppose **any fixed labelled terminal graph** reports only true
minimum basis members on every order. It may omit winners. Let D be
the smallest number of labels whose deletion lowers matroid rank
(the minimum cocircuit size), for positive rank.

Every path joining distinct terminals uses at least D different labels.
Otherwise put all labels outside that path's label set first. They span,
so all true winners have appeared. But the two terminals still communicate
and must eventually separate. This would report a loser.

Discard components with fewer than two terminals. In each remaining
component double a spanning tree and take a tour. Between first visits
to successive terminals, including the cyclic return to the first,
the tour uses at least D steps. Thus with t remaining terminals,

    D t ≤ 2e,     number of reports ≤ t ≤ 2e/D.

Every report increases the number of terminal classes. Alternatively,
charge the first ceil(D/2) directed steps of a shortest path from
each terminal to another. No directed edge can be charged twice,
since its tail would lie at distance below ceil(D/2) from two
terminals. This gives the slightly weaker 4e/D bound locally.

The bound holds on **each** order. Mixing universally sound graphs
independently of weights gives at most 2 E[e]/D expected reports.
For the uniform rank-n/2 matroid, D = n/2+1. Even a linear fraction
of winners requires quadratic graph size. This is a representation
lower bound. It says nothing against ordinary selection, exploiting
repeated labels in large graphs, or graphs chosen after comparisons
and sound only conditional on the transcript.

The same argument applies to union-only table graphs with D equal to
the minimum Hamming distance between distinct rows. Removing fewer
than D columns leaves all distinct rows distinguishable. For example
use r = 2^k rows indexed by binary k-vectors, with columns all nonzero
binary linear forms and all singleton indicators. The distance is at
least r/2. Listing the indicators first gives r−1 splitters, so any
fixed exact terminal graph needs Ω(r²) edges even though the table
has only 2r−1 columns. [Mixed tables](../projections/MIXED_TABLE.md) handle this
very example in linear comparisons by other means.

## Verification

[Lean](../../LinearMatroid/SplitForest.lean) checks the walk and first
difference equivalence given an inclusion schedule, the local Kruskal
criterion given component equivalence, and the distance argument for
distinct charges. The enumeration, comparison costs, tour bound and
matroid reductions are written proofs. [Executable checks](../../scripts/check_split_forest.py)
compare both forests to direct first differences and count graph edges
on binary tables through four rows and three columns in every order.
