# Localising disagreement after deleting the exceptions

[Splitting at a rank cost](RANK_SPLIT.md) extends the strong component
argument to recursive cuts. A complete bipartite set of backward
exchanges can cost one unit, independent of its vertex cover.

The [earlier decomposition](BATCH_CELLS.md) uses strong components
before removing exceptional labels. Here we split **after deletion**.
This can break one large component into many pieces. Their two local
matroids need no longer agree, but there is a shared rank budget for
all the differences.

Consider two strict orders P,Q with their greedy bases G,H. Contract
common winners and delete common losers. We continue to write M,G,H
for the reduced matroid and complementary bases of size d. Remove
k labels Z from both exchange graphs. As usual we seek disjoint
inversions inside intersections of the two surviving reversed
component partitions. The paths certifying membership must avoid Z.

**Results.** On the remaining labels direct every fundamental exchange
at G and at H from the basis member to the outsider. Use both full
graphs, including exchanges whose comparison does not reverse.

* Across the strongly connected components, at most k components
  have different local matroids. Every other component has a perfect
  inversion matching in the required intersections.
* If the k largest components together contain L labels (or use all
  components if fewer), the matching loss is at most (k+L)/2.
* If every component is a singleton or a simple directed cycle, the
  loss is at most **floor(3k/2)**, regardless of the cycle lengths.
  In this case common exchange edges alone suffice. There is no
  bound on the number of arcs between components.

These are matching bounds for two orders. They require no assumption
on representability. They do not tell an optimisation algorithm how
to learn either order.

## Three matroids, one ordered partition

Let U be the surviving labels. Take R to be the restriction of M
to U, A to contract G ∩ Z and delete H ∩ Z, and B to contract H ∩ Z
and delete G ∩ Z. The surviving basis labels X = G − Z and Y = H − Z
are bases in A and B respectively, with induced fundamental graphs.
They are optimal in their original orders.

Take the strong components in topological order. In each of the
three matroids contract the union of the preceding components and
restrict to the current one. Call the three local ranks f,a,b.

Every component prefix is spanned in A by its own X labels, since
every fundamental support of a prefix label stays inside the prefix.
Thus a is exactly the local X count. The local fundamental graph is
induced. Contract the earlier X labels, discard the now-loop earlier
outsiders and note that the current outsiders have no later basis
members in their supports. The same reasoning applies to B and Y.
In particular a+b is the component size. Optimality of both local
bases follows from the inherited exchange comparisons.

On every local subset the rank increments of R dominate those of
both A and B by diminishing returns. Define the defect

    δ = (f−a) + (f−b).

Since ranks telescope over ordered slices,

    Σ δ = 2 r_M(U) − (2d−k) ≤ k.

This holds for every topological order. If f = a, the local matroids
of R and A coincide. Indeed along any scan of the component every
increment in R dominates that in A, and the totals agree. Put any
subset first to obtain equality there. The analogous assertion holds
for B. Thus all but at most k components have both local matroids
equal to R. Apply the [dot matching theorem](DOT_CELLS.md) within
each such component. The walks lift to the surviving graphs since
the local exchanges are induced. Discarding the remaining components
loses at most (k+L)/2 pairs including the original exceptions.

A slightly sharper accounting uses the actual local defect. For
example it suffices that each positive-defect component has size at
most Cδ to get loss at most (C+1)k/2. Components with identical
A and B can always be solved locally even if R gives a positive defect.

## Why arbitrarily long cycles can be cheap

In a component with local ranks f,a,b, apply the [joint seed
test](JOINT_SEEDS.md) to its two local matroids with no precedence
constraints. Let τ be the smallest seed count. The scan achieving
τ has a+b−τ distinct winners across the two matroids together. All
are winners of the same scan in the local R. Hence

    f ≥ a+b−τ,          δ ≥ |component| − 2τ.

For a singleton one local matroid has a loop, so τ = 0. On a simple
directed cycle every edge identifies a parallel pair in one of the
two local matroids. Indeed the head has that tail as its entire local
support. Start with one label and propagate around the cycle. Thus
τ ≤ 1. A cycle of length at least four spends at least half its size
in defect. A cycle of length two is a common exchange, necessarily
reversed since the two bases are optimal in opposite directions.

There are no odd cycles by bipartiteness. Singletons and long cycles
together therefore contain at most 2k labels. Adding k removed labels
proves the bound. More generally any component with τ bounded below
half its size by a fixed fraction pays for itself in the same way.

[SeedCharge.lean](../../LinearMatroid/SeedCharge.lean) verifies the rank
charge from spanning witnesses, equality on all subranks of a clean
slice, the telescoping count of positive defects and the cycle
arithmetic. The graph reduction uses the earlier dot theorem. The
induced-graph and cycle interpretations are written proofs.

## Why varying a mask alone can fail

Here is a family separating the new argument from the
[last-competitor test](LATE_SUPPORT.md) at the fixed original orders.
In an n by n grid use two G labels x₀,x₁ and two H labels y₀,y₁
per cell. Prescribe these ordinary exchange arcs.

* Within each cell use x₀ → y₀ → x₁ → y₁ → x₀, with X tails at G
  and Y tails at H.
* From every x add arcs to both y labels of every later cell in its
  row. From every y add arcs to both x labels of every later cell
  in its column. Here later means increasing column or row index.

In P process rows in increasing order. Within a row list all x in
decreasing column order, then all y in decreasing column order.
In Q process columns in increasing order. Within a column list all
y in decreasing row order, then all x in decreasing row order.
Use index 0 before 1 within a family and cell.

For a binary realisation use the [block completion](ADJACENT_BUDGET.md#opposed-chains-in-a-binary-matroid).
The ordinary G matrix is unit block triangular. Put extra G labels
first in P and last in Q, and extra H labels last in P and first in
Q. This certifies both greedy bases. Removing all extras leaves
precisely the within-cell arcs reversed. Both reversed graphs are
perfect matchings with no common edge, so all 2n² pairs are bad.

For **any** mask of x labels in a row, consider the first cell in
increasing column order with a retained x. Every later y has both
of that cell's x labels in its support. The last retained competitor
in P must therefore come from that first cell. Earlier cells have
nothing retained. The cell itself can return only its own retained
labels. This limits a test to two answers per row, even without the
colour constraints. Interchanging P,Q exchanges rows and columns.
Duality transposes the supports and reverses the orders, giving the
same argument from the other end. Thus mixing the four fixed-order
directions still requires at least n tests to account for 2n² labels
at a rate of one per returned label.

In contrast the strong components are the individual cells. A single
scan in row-major order using y₀,x₀,x₁,y₁ per cell needs only y₀ as
a seed in each. It certifies total defect at least 2n². The example
has many exceptions, so it gives no lower bound against linear loss.
It also leaves open tests that change the orders themselves.

[The binary checker](../../experiments/seed_grid.py) verifies the matrices,
both orientations, the masks on a representative line in all four
directions and the actual greedy scans for n from 1 through 7.
