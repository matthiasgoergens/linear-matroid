# Repairing canonical pairs after contraction

In [robust disagreement matching](../exchanges/DOT_CELLS.md), deleting two labels
can break every canonical pair. We can change the pairing. Here is a
bound that charges repeated visits to the same components only once
per path. It needs no bound on the number of runs of either order.

## Result

Contract common winners and delete common losers of strict greedy
orders P,Q. Now G,H are complementary bases of size d. Delete k labels
Z from the two reversed exchange graphs. Call the surviving components
at G rows, those at H columns. Every survivor lies in a cell (row,
column). We seek disjoint inversions from G to H inside cells.

Form three minors on the survivors. A contracts G ∩ Z and deletes
H ∩ Z, B does the opposite, and C contracts all Z. Put s = rank(Z).
In C take the [canonical dots](../exchanges/INVERSION_MATCH.md) between P and Q.
Make a bipartite graph on rows and columns, with **one edge per cell**
occupied by any endpoint of these dots.

**Forest bound.** If this graph is a forest with b edges, at least

    d − s − b (2s − k)

pairs can be recovered. In particular, boundedly many cells arranged
as a forest suffice for linear loss. More locally, each of 2s − k
paths pays only for the edges of the forest separating positions
visited by that path. This can work with arbitrarily many cells.
There is also a version with cycles below.

## Where the paths come from

A dot x → y in a matroid L is the first Q position y where adding x
no longer increases rank over the strict P prefix of x joined to the
growing Q prefix. These dots biject the P and Q winners, including
common winners. Transposition swaps the orders. A dot with distinct
labels is an inversion. By the [single dot argument](../exchanges/DOT_CELLS.md),
every A dot stays in one row and every B dot in one column, since
fixing the deleted labels according to a basis induces its surviving
fundamental graph. In particular the P winners of A are G minus Z
and the Q winners of B are H minus Z.

Compare C to D = A or B. Whenever adding an element increases rank
in C it increases rank in D on the same set, by diminishing returns.
Thus C winners are D winners in either order. In particular C dots
go from G to H. For a shared P winner the D partner occurs weakly
later in Q. The transposed statement holds for shared Q winners.

Superimpose the two dot matchings on separate P and Q copies of the
labels. Remove common edges. Between two C dots (x,y), (u,v) linked
by a D dot u → y we have

    P(x) < P(u)     and     Q(y) > Q(v).

This rules out alternating cycles. Each remaining path has one extra
D winner at each end, on opposite shores. Hence there are exactly
rank(D) − rank(C) paths, including single edges. Summed over A and B
this gives 2s − k. No refitting of the two bases is needed.

Read each path from its extra Q winner towards its extra P winner.
For A record the row of x then the row of y for each successive
C dot (x,y). The latter equals the next starting row by the linking
A dot. Thus we have one walk on row names, one step per C dot.
For B do the same on columns. Common edges contribute zero change
to the respective coordinate.

## Rematching by Hall's theorem

Partially order C dots by increasing P position of their source and
decreasing Q position of their target. From a dot i we can match
its source to the target of **any** dot j ≥ i in the same endpoint
cell, meaning cell(xᵢ) = cell(yⱼ). Indeed

    P(xᵢ) ≤ P(xⱼ) < P(yⱼ),    Q(yⱼ) ≤ Q(yᵢ) < Q(xᵢ).

For a cell e and a downset T of dots put

    Δₑ(T) = # targets in e in T − # sources in e in T.

The exact number of unmatched targets in e under this rule is the
maximum of Δₑ over downsets. For any subset of targets in the cell,
take the downward closure of their dots. Its cell sources are exactly
their neighbours, and its cell targets include the original subset.
Conversely targets in a downset have all neighbours inside. Apply
Hall's deficiency formula. **Each cell may choose a different T.**

For an edge e of the forest remove e and take the side containing
its row. Then Δₑ is the change in the number of endpoints on that
side counted by row, minus the change counted by column. Every
other cell cancels. A downset takes a prefix of each walk, so the
change telescopes to the last bit minus the starting bit. A row walk
pays at most one, and only if it starts outside and ever enters.
A column walk pays only if it starts inside and ever leaves. These
charges are independent of T. Walks with no steps pay nothing.
Summing over cells proves the result since C has d − s dots.

For disconnected forests the other trees can be put on either side
of each cut. For walks visiting several trees one can first join the
trees by dummy edges and ignore their charges. In a tree the number
of potentially charged edges per walk is bounded by the size of the
minimal subtree connecting its visited vertices.

## Allowing cycles

Choose any spanning forest. Lose at most all targets in nonforest
cells. For each forest cut the row change minus column change also
counts crossing nonforest cells with sign +1 if their row is inside
and −1 otherwise. To upper bound Δₑ add the number of sources in
each positive such cell and targets in each negative one. In
particular each nonforest cell costs at most its total endpoint
count times one plus its forest distance. This tolerates sparse
exceptions to the forest condition. Dense cycles remain a problem
because row and column changes alone cannot see circulation.

## Binary example

Take even m ≥ 4. Use coordinates h and y₁,…,yₘ over the binary field.
Put zᵢ = yᵢ + yᵢ₊₂ with missing terms zero. Take G consisting of xᵢ
and I, and H consisting of yᵢ and J, where

    J = h,   I = h + Σ zᵢ,   x₁ = z₁ + h,   xₘ = zₘ + h,
    xᵢ = zᵢ otherwise.

Put G first in P with x increasing and H first in Q with y decreasing.
Delete I,J. In A we substitute h = Σ zᵢ. This change of coordinates
from z to x is its own inverse since the sum is unchanged. Thus G
is a basis. There is one row. Indeed yₘ = zₘ touches all x except
xₘ, and y₁ = z₁ + z₃ + … + zₘ₋₁ touches xₘ and x₂. In B we set
h = 0, giving exactly two columns by parity.

In C we further impose Σ zᵢ = 0. The y suffixes span the same spaces
as z suffixes. The C dots are xᵢ → yᵢ₊₁ for i < m, since the earlier
x prefix and the suffix above i+1 leave two coordinates with one
relation. **Every dot crosses columns.** Yet the one B walk alternates
between just two columns. Only the cut at its starting column charges
it. The rule recovers m−2 pairs, explicitly xᵢ → yᵢ₊₂ for i ≤ m−2.
The unrestricted diagonal matching recovers m. This example illustrates
the accounting, and is also covered by the earlier basis-first result.

## Verification scope

[Lean](../../LinearMatroid/QuotientPaths.lean) checks dot monotonicity, the
strict shift, forward inversions, and the forest deficit estimate given
the walk accounting identity and isolating cut. The alternating path
decomposition, construction of those inputs, Hall argument and example
are mathematical proofs here. This is a structural bound for two known
orders. It does not provide a linear comparison algorithm by itself.
