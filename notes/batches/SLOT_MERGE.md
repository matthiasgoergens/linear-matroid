# Dropping rows can unlock a whole subtree

[Anchoring a sample](ROW_ANCHOR.md) replaces the pre-merge slot
count with a penalty on discarded rows.

Take a binary tree on the m predicted winners H in the
[tree of charges](TREE_CHARGES.md). The tree and eligibility are
public. Any tree can be refined to binary, preserving its old nodes.
For each outsider y a slot at a node costs one and covers all hits
of y below the node. It requires every retained row there to be
eligible for y. Call an ineligible row a hole for y.

The earlier [fixed tree algorithm](TREE_CHARGES.md#a-linear-comparison-algorithm-even-with-quadratically-many-slots)
tests eligibility before dropping rows. Here a dropped row can
unlock arbitrarily many merges, even on a tree of unbounded depth.
We do not have to predict which rows these will be.

## Guarantee

The original slots of y are its maximal hole-free nodes before
dropping anything. Every possible hit belongs to one original slot.
Consider any benchmark with the following choices, allowed to see
the true order.

* Ignore hits from rows L and forgive holes at rows R. Count a row
  in both sets twice.
* Cover all remaining hits by b slots containing no unforgiven hole.
  Count t distinct **original** slots containing remaining hits.

For every fixed positive integer k and fixed ε > 0 we can return
S ⊆ H with a certified bound s on the number of mistakes in S, using
expected O_{k,ε}(n) comparisons on n ground labels, with

    E[|S| − k s] ≥ m − |L| − |R| − k b − ε(n+t).

One run competes in expectation with every such benchmark.
In particular, if retaining W and then merging costs b, take
L = H minus W and R just the holes in the purchased nodes. Thus
|R| ≤ m−|W|. A discarded row that creates no hole there costs only
once. One can also include its hits for free if already covered,
removing it from L.

For t = O(n) we can make the additive loss an arbitrarily small
constant fraction of n. This permits many more than n hit pairs.
The restriction on t matters. Even a single hole on a long path
can fragment a slot into Θ(m) pieces independently for each of
Θ(m) outsiders.

## Example

In a binary vector matroid take the coordinate basis h,x₁,…,xᵣ.
The other basis consists of a copy of h, the sum y of all xᵢ,
and copies of x₂,…,xᵣ. Start with the empty transcript, guess the
coordinate basis and use fundamental exchange eligibility. Put y
first in the true order, then all coordinates, then all copies.

Take the tree built from h by adjoining x₁, then x₂, and so on,
as successive siblings of the tree built so far. Every xᵢ hits y
and h is its only hole. The original slots for y are all singletons.
At k ≥ 1 the old fixed tree objective can earn at most one on this
tree. With L empty and R = {h}, one root slot suffices. We have
t = r, b = 1 and score at least r−k before approximation loss.
A different public tree could also fix this example. It separates
the two benchmarks on the same tree.

## 1. Expose a short list of original slots

Choose a fixed integer a with 1/a ≤ ε. Make a copies of each row.
Run one [grouped pivot scan](GROUPED_PIVOT.md) against the original
slots, grouping slots by outsider and giving each row copy a group
of its own. Active edges are hits. Copies of a row are all victims
or all kept, since the first kept neighbour kills them all and
the first kept copy kills every live neighbour.

Discard victim rows U. Let B be the victim slots. Every hit of
a surviving row belongs to B. The symmetric edge masses of the scan
give

    E|B| = a E|U| ≤ am,       a E|U minus L| ≤ t.

Indeed the mass touching copies of rows outside L can only reach
the t slots of the benchmark. This step costs expected O(an)
comparisons. No hit lists have to be reported.

## 2. Compress each outsider's tree

Keep just its leaves from B, viewing an entire original slot as
one leaf. Keep their branching points in the original tree, removing
unary paths. Ignore an outsider with no such leaf. Each fork retains
its **original** subtree for testing holes, including rows pruned
from the diagram. Write f for the total number of forks, at most |B|.

This loses no benchmark purchase. A node covering required hits
inside just one original slot can be replaced by that slot, which
is always eligible. For hits in several original slots take the
lowest common ancestor of those slots. It is a retained fork and
lies inside the old purchased node. Empty purchases disappear.
This argument also works when B contains unused leaves.

## 3. A discount for each fork

Make a bipartite graph on the surviving rows and the compressed trees.

| Left | Right | Edge condition |
|---|---|---|
| Row x | Original slot in B | x hits its outsider in that slot |
| Fork v | Original slot in B | The slot descends from v in the same tree |
| Fork v | Row z | z is a hole for that outsider in the original subtree of v |

Both copies of each row cost one. Leaves and forks cost k.
Only the first line needs comparisons. The other edges are always
present. They can also be implemented by giving every fork a known
key dearer than every right vertex, with fixed tie breaks.

**Exact identity.** Fix the selected row copies L',R'. The minimum
remaining cover cost is k(f+b'), where b' is the minimum number of
slots after ignoring hits on L' and holes on R' among survivors.

To encode a plan, first remove nested redundant purchases for each
outsider. Select all leaves under purchased nodes and every fork
except those at or below a purchase. Every omitted fork has all its
leaves paid and all its holes forgiven. A purchase covering d leaves
saves d−1 forks, for a net cost of one above the fork baseline.

Conversely take every highest omitted fork as a purchase, plus
each selected leaf outside these purchases. All holes in a purchased
fork are forgiven. Each such fork with d leaves forces all d leaf
payments and can save at most d−1 fork payments. Thus the number of
purchases is at most the number of paid tree vertices minus f.
All required hits are covered. This direction works even for a
nonminimum cover and reads only the vertex choices.

## 4. Approximate the cover

Use [bipartite pivot descent](../certificates/PIVOT_DESCENT.md) with fresh coins and
relative tolerance η ≤ min(1, ε/(1+ka)). Expand each cost-k vertex
into k twins. There are O(m+k|B|) vertices, hence expected O(n)
comparisons at fixed parameters. Conditional on the scan the optimum
is at most m+kf by taking every left vertex. The expected excess
above optimum is therefore at most η(m+kam) ≤ εn.

Delete both kinds of selected rows and use the decoded slots.
The tree theorem certifies the survivors because every retained
hit is covered and no retained hole occurs in a purchase.
Their score is at least m−|U|+kf minus the cover cost. The original
benchmark restricted to survivors yields a cover of cost at most

    |L minus U| + |R minus U| + k(f+b).

Substitute and use the scan bound on |U minus L| to obtain the claim.

## Scope and checks

This gives a new sufficient condition for the [noisy reduction](../certificates/NOISY.md)
at k = 96. It remains open whether every two-basis input admits a
linear-comparison preparation with positive linear benchmark score
and linear expected t. The hierarchy is still supplied in advance.

[Lean](../../LinearMatroid/SlotMerge.lean) proves both directions of the
fork discount identity on arbitrary compressed binary trees with
fixed row choices. The coverage predicates record whether all leaves
are selected and whether all holes at a fork are forgiven.
[The checker](../../scripts/check_slot_merge.py) compares the compressed graph
with arbitrary purchases on the original tree for all binary shapes
through five leaves, four row states and all supersets of required
original slots. It checks 34,415 cases. Compression, the scan and
the expected comparison bound are written proofs.
