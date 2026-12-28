# Only cycles that coexist at a price cut need to agree

Fix a basis B of an arbitrary matroid M. Read labels cheapest first
with public tie breaks. Draw an edge bx from row b in B to column x
outside B if B−b+x is a basis **and x is cheaper than b**. Call this
graph H. Imagine the edge switching on when x arrives and off when b
arrives. A cycle is live at some cut precisely when its last column
precedes its first row. Individual edges can all improve without ever
being on together.

Partition the edges of H into pieces, each induced on its endpoints
in H. A mixed cycle uses several pieces. Let τ be the minimum number
of vertices meeting every mixed cycle that is ever live. The same
vertices have to work across all cuts.

**Theorem.** There is a proxy matroid N constructed from the pieces
whose greedy basis differs from the true one in at most **2τ labels**
(symmetric difference). In particular it is exact when τ = 0. For
fixed piece size and O(n) improving edges this gives expected

    O(n + τ L (1 + log₂ L)) comparisons,    L = h log₂(2h), h = 1 + log* n,

on each order given the partition after learning H. Neither τ nor
a hitting set is needed. Structural computation is free. Below we
also give an automatic linear-comparison algorithm when H has bounded
degree and admits bounded pieces with τ = 0.

The [matching prediction](../adaptive-tests/SLOT_PACKING.md) is the
one-edge version on improving edges. Larger pieces keep the actual
matroid dependencies inside each piece. The glue is matroid union.

## One slot per incident piece

For each piece i with rows Rᵢ and columns Cᵢ use the operand

    Mᵢ = (M / (B − Rᵢ)) restricted to Rᵢ ∪ Cᵢ.

Include a singleton operand for each isolated row. Isolated columns
are loops. A row b in d operands gets d−1 new dummy labels. Arrange
its operands in an arbitrary path. Each path edge gets one dummy,
parallel to b in both adjacent operands and absent elsewhere. Keep b
itself in all d. Take the matroid union and contract all dummies.

In the union, independent sets split among the operands with each
label used once. The sum of operand ranks is attained by B and the
dummies. Indeed for each row put b in any of its slots and orient
its path away from that slot, assigning each dummy to the head of
its edge. Thus B is a basis after contraction. Even a row of high
degree adds at most two dummy occurrences per slot.

Call (D,Y) a square if D ⊆ B, Y ⊆ E−B and |D| = |Y|. It passes in a
matroid if B−D+Y is a basis. It passes in N iff D and Y partition
into squares (Dᵢ,Yᵢ) supported in the corresponding pieces, each
passing in M. Indeed all operands must be full, and the row copies
leave exactly one vacant slot per missing row, none otherwise.
Conversely put the vacancy where specified and use the same path
orientation, rooted at that vacancy. The local test is exactly the
one in M by contraction.

Every passing square has a perfect matching in the fundamental graph
before price filtering. After contracting B−D, any subset of Y is
independent and spanned by its neighbours in D, so Hall applies.
For a local passing square the matching uses edges of the piece
**when the square is live**, since all its columns precede all its
rows and the piece is induced. This qualification matters. A local
minor can restore nonimproving edges. The improving graphs of M
and N agree by the single-exchange test.

## Why the prefix ranks agree when τ = 0

At a cut let U be rows still to come and V columns already seen.
The rank of the prefix is

    |B−U| + max {|D| : D ⊆ U, Y ⊆ V, (D,Y) passes}.

Contract B−U, take a maximal independent subset of V and complete
with rows of U. This proves the formula in either matroid.

Consider any such square. Without a perfect matching it fails in
both. Otherwise index matched pairs (bᵢ,xᵢ) and draw i → j when bᵢ
supports xⱼ. Process strongly connected components in topological
order. In either matroid the square passes iff every diagonal
component square passes.

Here is the rank argument. Split off the first component. Write A
for B−D, E for A plus the first rows, F for A plus the first columns,
J for the remaining rows and Y' for the remaining columns. F is
spanned by E since there are no incoming arcs. Either full success
or success of the first diagonal forces r(F) = r(E), since the
remaining |J| elements can add at most |J| ranks. Then E and F span
the same flat, and replacing F by E leaves the test on Y' unchanged.
Iterate with E as the new exterior.

In a nonsingleton component every nonmatching arc lies on a directed
simple cycle. Expanded through the matching this gives a live even
cycle. Its edges belong to one piece, and the matching edge at each
index identifies the same piece across incident arcs. Thus all
internal edges have one colour, also true for a singleton. A passing
diagonal in M can use that one operand in N. In reverse, every local
allocation witnessing success in N gives local matchings, so every
nonempty allocation must use that very piece. Hence the diagonal
passes in M. This proves equality for every prefix and therefore
for the greedy outputs.

## Paying twice per exceptional vertex

Take any hitting set of size τ. In both matroids contract its rows
and delete its columns. On unmarked squares the basis test is
unchanged by this projection, with the contracted rows understood
as present. The same prefix proof now gives identical projected
answers T. No new mixed live cycle can appear.

Write R for the marked rows and C for the marked columns. Here is
a common centre for the two original answers, the mask W = T ∪ C.
It deliberately guesses every marked row out and every marked
column in.

In either matroid of rank r let G be the original greedy answer.
Contract just R and run greedy on the rest, obtaining P. Every
pick of P is in G since contracting rows can only enlarge the
span of the earlier labels. Every pick of P outside C survives
deletion of C by the reverse argument. Thus P ⊆ G ∩ W. Since
|P| = r − |R| and |T| ≤ |P|,

    |G △ W| ≤ |G| + |W| − 2|P| ≤ |R| + |C| = τ.

The triangle inequality gives 2τ. A binary all-ones two-by-two square
with both columns first and one edge per piece attains equality.

## Finding the pieces

[Correct guesses](../batches/BUCKET_GRAPH.md) that all fundamental
edges are nonimproving to learn H. This takes expected O(n) when
|H| = O(n), even for a dense original graph. The proxy is a minor
of a union with bounded operand sizes and linear total incidence,
so [the sparse table theorem](../adaptive-tests/ROUTE_TIMES.md)
solves it in expected O(n) on the fixed order. Apply
[repair](../repair/SAMPLE_POTENTIAL.md) with the
[general solver](../general/FUTURE_TREES.md). All comparison bounds
allow exponential structural work.

For fixed k and bounded degree compare all pairs within distance k
in H. Start with individual edges. Merge all edges of each ever-live
simple cycle of length at most k. Repeatedly absorb the entire class
of any edge between endpoints of a class until each class is induced.
If a valid induced partition with at most k vertices per piece and
τ = 0 exists, every merge stays inside one of its pieces. Longer
cycles cannot be live under that hypothesis. Thus the discovered
partition suffices. If a class overflows, fall back to the general
solver. Otherwise repair handles any missed long cycles. For k = 4
even the degree restriction can be dropped when |H| = O(n), since
every four-cycle in H is automatically live.

## A connected example where matching loses linearly

Start with a connected cubic bipartite graph of arbitrarily large
treewidth. Replace each edge bx by a private path

    b — c₁ — r₁ — c₂ — r₂ — x

and attach a new square with columns a,z and rows f,g by the bridge
r₁a. Take the binary matroid [I | A] with exactly these incidences.
Use the following tiers, breaking ties arbitrarily within each.

    x,c₂  <  r₂  <  c₁,a  <  b,r₁  <  z  <  f,g

Every edge improves. A cycle traversing any full path cannot be live
because r₂ precedes c₁. Only the attached squares need grouping.
The static graph remains subcubic and contains the original subdivision.
At the cut just after all z, the only remaining rows are the pairs
f,g. Each square contributes rank one over the earlier rows, while
matching predicts two. Thus even the prefix counts disagree by the
number of original edges. Four-vertex pieces give the exact answer.

The [separated triple construction](../graphic/TRIPLE_BOUNDARY.md)
warns against inferring tractability from static sparsity alone.
If all columns arrive before all rows, every cycle is live. The
present argument gives no universal bound on piece size or τ.

[Lean](../../LinearMatroid/LiveCycles.lean) proves the two-block rank
equivalence, contextual replacement and the 2τ bound given agreement
of projected scans. The graph, union and repair
arguments here are written proofs. The [small checker](../../scripts/check_live_cycles.py)
enumerates local allocations via matchings and checks the error
bound on binary examples and the Vámos matroid.

[Defect routes](../adaptive-tests/DEFECT_ROUTES.md) use the predicted
allocation to ignore cycles through unselected labels in row projections.
