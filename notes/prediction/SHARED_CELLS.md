# A symmetric rank formula for disagreement between two orders

[A menu algorithm](SPLIT_SAMPLE.md) finds a useful two-layer layout when both local matroids have small components and a short list contains a good split.

[A round lower bound](../lower-bounds/PREFIX_ROUNDS.md) rules out preparing bounded-size rows in a constant number of linear batches.

The [endpoint bound](GRID_DEFECT.md) can charge the same disagreement
at every boundary. Here is a way to charge for it once. It gives a
test for a proposed layout using just ranks of unions and intersections.
Neither order needs to fill any prefix of the other exactly.

## Two ordered partitions

Let rows X partition the ground set in layout order. Let columns Z
partition it in actual price order. Use strict prices throughout.
For a cell (X,Z) let D be the **union** of all earlier rows and
all earlier columns. Write + for set union and define

    g(X,Z) = r(D + (X ∩ Z)) − r(D),
    w(X,Z) = r(D + X) + r(D + Z) − r(D + X + Z) − r(D + (X ∩ Z)).

Both are nonnegative by monotonicity and submodularity. In particular
w measures how much the two exclusive parts of the row and column
depend on one another after contracting D and their common cell.
Empty cells can have positive w.

Let A be greedy visiting rows first, inside each row by actual price.
Let Y be greedy visiting columns first, inside each column by row,
with the same price order inside each cell. Then Y fills all column
prefixes to rank. Write N for the direct sum of the price slices.
We have

    r(M) − r_N(A) ≤ |A − Y| ≤ W = Σ w = r(M) − Σ g.             (1)

Indeed run greedy in a cell after contracting D. Both scans have
only a subset of D as predecessors before this cell. Thus all g
local winners win in **both** scans by diminishing returns. Summing
proves the inequality. For the equality, w+g is the mixed difference
of the rank of the union of a row prefix and a column prefix. It
telescopes over the rectangle to r(M).

The formula is unchanged on transposing the two partitions.
Refining either partition can only increase W. For
example on splitting a row in two, the second half of each cell
has the whole first subrow contracted in the new g calculation,
where the old one contracted just the first half of that cell in
addition to D. Diminishing returns gives the assertion.

## A second bound from the dual

Reverse both partitions and the within-cell order and take the
dual. The two greedy bases are now the complements of A and Y.
The new score W* bounds the very same distance. **It need not equal
W.** For the rank-one uniform matroid on three elements with singleton
orders 123 and 321, no element wins both scans, giving W = 1.
In the rank-two dual no element survives contracting the union of
its two preceding sets, giving W* = 2. The actual distance is one.

One can combine the scores separately in each cell T. Write a and
y for the counts selected in T by the respective scans. These are
rank increments fixed by the two partitions. The primal scan gives
at least g common winners and the reversed dual gives at least g*
common losers. Therefore

    |(A − Y) ∩ T| ≤ min(a − g, |T| − y − g*).

Summing these minima gives a bound no larger than either score.
The inputs to the bound still depend only on the cell's row and
column endpoints. In particular the shortest path below also works
for this improved score. The zero equivalence below concerns W itself.

For bounded row sizes one can go further. For each cell separately
enumerate its internal orders and take the maximum number of A-only
winners when the two scans use the same internal order. The earlier
sets in each scan are fixed. Thus these maxima can be attained
simultaneously by concatenating the chosen cell orders within each
column in row order. Their sum is the **exact worst distance** over
all price orders respecting the columns. It too is an additive column
cost, computable in polynomially many rank evaluations for fixed row
size. It always improves or matches the bound using both polarities.

## Comparison with the endpoint cost

Fix a row with entry C and exit U = C + X. Let Q denote the prefix
strictly before column Z. The row sum of w is

    r(U) − r(C) − Σ_Z g(X,Z) ≤ d(U) = r(U) − r_N(U).            (2)

For equality telescope w+g along that row. For the inequality,
start with C contracted and add columns successively, within each
adding its intersection with U first. The first increments are g.
The remaining increments total r(M) − r(C) − Σ g. Each is no larger
than in the same scan starting with nothing contracted, because the
predecessors now include C. In that uncontracted scan the first
increments sum to r_N(U), hence the remainder is r(M) − r_N(U).
This proves (2). One can still [skip a run](GRID_DEFECT.md#skipping-a-long-stretch)
with one diameter charge whenever that is cheaper.

In particular W = 0 exactly when one basis fills both chains.
Sufficiency follows from (2) since such a basis makes every d(U)
zero. For necessity use A = Y in (1). The formula also gives an
upper bound when no such basis exists.

Take k disjoint parallel pairs whose dear members start the layout
and whose cheap mates end it. Surround m more pairs, each cheap
first, with those two groups. Use singleton rows and columns.
The endpoint sum for the full price chain is at least 2mk.
Yet W = k. Each intact pair contributes one to Σ g, and each
reversed pair contributes zero. This holds for all interleavings
of the pair prices. It also illustrates why counting only nonempty
cells for w would give a wrong answer.

## A target for the comparison problem

Use the constants from the [two-order criterion](HIDDEN_GRID.md).
After expected O(n) preparation choose bounded-size layout rows.
It suffices with probability at least ρ that **some** partition into
price columns has at least δn positive-rank slices and W ≤ 2εn.
Compute A by sorting each row. The partition can be chosen in
hindsight since (1) gives exactly the defect required by the paid
projection argument. The same proof works with a conditional mean
bound on W and with any row solver computing A in expected O(n)
comparisons. Conversely an exact solver can list its basis first
in singleton rows, so all price prefixes are compatible.

For a known hypothetical order there is an inexpensive way to score
a layout. Give each interval of the order the sum of w over rows
for that column. This depends only on its two endpoints, since Q
is already known. A shortest path through the price positions with
a counter for the number of positive-rank steps minimises W exactly.
This uses polynomially many rank evaluations. The algorithm need
never run this calculation on the unknown order.

The open issue is choosing rows with a small score on sufficiently
many posterior orders. A bad score alone cannot prove hardness.
For example a large set of reversed private pairs is easily solved
by comparing the mates directly.

[Lean](../../LinearMatroid/SharedCells.lean) proves the common-cell
greedy bound, corner submodularity and the final row arithmetic.
Telescoping, duality and the reduction are written arguments.
The [checker](../../scripts/check_grid_defect.py) compares both
scans, verifies the corner and row bounds and checks the zero
criterion on every pair of partitions of the sampled orders.
