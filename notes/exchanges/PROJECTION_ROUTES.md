# Charge projection errors to disjoint paths between unknown changes

[All single extensions](PROJECTION_FAN.md) halve the deficit up to a charge for branching on the receiving shore.

After [nominations](NOMINATION_CHAINS.md), many labels can still be
undecided. We can sometimes predict all their memberships in two
linear passes without learning any exchange partners. The obstruction
is a packing of paths **in the hidden graph of improving exchanges
between changed labels only**. We also allow errors in the passes.

## Statement

Minimise in a strict order on an arbitrary matroid with reference
basis B. Let G be the true answer, X = B−G, Y = G−B and k = |X| = |Y|.
In the graph H on X and Y join x to y when B−x+y is a basis and y
is cheaper than x. Suppose U ⊆ X and C ⊆ Y are certified. For example
use all non-self nomination targets, in expected linear comparisons.
Set

* p = maximum number of vertex-disjoint paths in H from X−U to Y−C,
  including single edges as paths.
* h = number of rows in X with at least three neighbours in C plus
  number of columns in Y with at least three neighbours in U.

In expected O(n) additional comparisons one can predict a membership
mask with at most

    2p + 2h

wrong bits. No hidden sets, bounds or path certificates are inputs.
The mask need not be a basis. Neither the degrees of common labels
nor even the degrees between the two unknown sets enter h.

Consequently put L = (1+log* n) log₂(2+2log* n). With
[repair](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
and the [general solver](../general/FUTURE_TREES.md) the expected cost
for the exact answer is

    O(n + (p+h) L log₂(2L)),

plus preparation. One can cap this by O(nL) by interleaving. In
particular a separator of size s between the two unknown sets gives
p ≤ s, even if the separator is unknown. If every such path has at
least d vertices then p ≤ 2k/d. One can pay for a separator first
and use distance in the remaining graph, giving p ≤ s + 2k/d.
If h = 0 and each component has all its unknown changes on one shore,
the prediction is already exact. This allows arbitrarily many
unknown changes globally on both shores.

## What an exact projection misses

First consider the conceptual optimum on B ∪ C. All of C still win
by restriction. Write P for the rows it drops. Then P ⊆ X and
|P| = |C|. The other projection is the same operation in the reversed
dual with U in place of C.

**Each x in X−(U ∪ P) starts a separate path to Y−C.** Take a perfect
matching from X to Y in H and a second matching from C onto P in H.
These exist by [feasible inversion matching](EXCHANGE_PACKING.md#a-feasible-inversion-matching)
applied first on the original instance and then on B ∪ C. In each
case choose an auxiliary order putting B first, and take feasibility
at B. Restriction preserves its fundamental incidences.

Direct the first matching towards columns and the second towards
rows. A missed row has no incoming edge. Follow its unique outgoing
edge and continue until the first column outside C. Walks cannot
join one another or enter a cycle since indegree is at most one.
This proves the claim. The dual argument starts at missed columns.
Use p **twice** since paths from different projections may overlap.
One can shorten each path by starting at its last row outside U.

An equivalent accounting works with arbitrary nonnegative vertex
tolls. Give each vertex a potential at most its toll plus its
successor's potential, using zero beyond a terminal. If every missed
row starts at potential at least d, summing cancels all internal
potentials and charges d per miss to the total toll. For a separator
take unit tolls on it and potential one on vertices cut off from the
terminals, including separator vertices themselves. For distance use
unit tolls everywhere and distance counted in vertices, capped at d.

## Making both projections inexpensive

Here is the actual row pass. Find the three cheapest neighbours
in C of each row (or all if fewer), by three batches of
[shared extrema](../../THEORY.md#verification-and-sampling). Compare
with the row and mark every row with at least three cheaper contacts
in C. Contract all marked rows in the restriction B ∪ C, solve, and
use its dropped rows P' together with U as the predicted losing rows.

This solve costs expected linear comparisons. In the reversed dual
of the restriction the reference basis is C. Contraction of the
marked rows becomes deletion. Every remaining outsider has at most
two improving contacts at that basis. This is exactly the zero-loss
case of the [hidden frame algorithm](../graphic/HIDDEN_FRAME.md),
or use [two forests](../graphic/PREDECESSOR_FOREST.md) with the
already identified contacts. Deleting other outsiders leaves each
fundamental circuit at C unchanged.

In this dual description deleting labels preserves every surviving
greedy winner. Therefore P−P' consists only of marked rows and has
size at most the row contribution to h. There are at most as many
new rows in P'−P because the original answer already used |C| rows
and the rank is still |C|. Taking the union with U can only reduce
the discrepancy. Thus this pass costs at most p misses from the
ideal projection and two errors per marked true change. Reverse
roles for the column pass and combine the two masks. This proves
the bound. In particular we can afford to mark a linear number of
common labels even when the desired error budget is zero.

## A tight path

Take the binary representation [I | A] with A the incidence pattern
of the path

    x₀ — y₁ — x₁ — y₂ — ... — xₖ₋₁ — yₖ

for k ≥ 2. All columns are cheaper than all rows. On each shore
price increases with index. The columns form a basis by triangularity.
The ordinary targets are exactly U = X−{x₀} and C = Y−{yₖ}.
Every column except the last points to the next row on the path,
and every row except the first points to the preceding column.

On B ∪ C the answer keeps x₀, the cheapest row that completes C
(omit row zero to see a triangular matrix). In the reversed dual
the last column likewise completes U. Both endpoints are missed.
Thus h = 0, p = 1 and the two errors use the same 2k-vertex path.
The example concerns this prediction rule only.

The general question is whether a linear preparation can always
supply U,C with small routing and overflow costs, or whether the
remaining short paths admit a cheaper correction. A complete
bipartite improving graph with all columns winning and singleton
nominees has p = k−1, even though ordinary selection solves the
uniform example. Thus the first nominations alone cannot make the
packing parameter small in general.

[ProjectionRoutes.lean](../../LinearMatroid/ProjectionRoutes.lean)
checks the potential bound from the two matching permutations and
the error arithmetic. Matching existence, the projection algorithm
and the use of repair above are written arguments.
