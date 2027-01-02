# Pooling without a column width bound

[Sampling a flat](FLAT_SCREEN.md) removes the forced nomination set from the exact repair bound.

[Pooling occurrences](POOLED_ROWS.md) used a fixed support limit k
and paid separately for every column needing more. The limit can
be removed. A column can now need arbitrarily many earlier parallel
classes, even on the inputs solved exactly in one pass.

## Result

Minimise with reference basis B of rows. Use the solved old order
of [pooled rows](POOLED_ROWS.md#statement). Rows stay in position,
columns can be delayed, and after every old prefix the nonloop
parallel classes on B have independent representatives. Such an
order is available on every input by the third deadline rule. Use
strict event markers throughout, identifying a stationary event with
its true marker.

Group rows into cells C by the old event g grounding them. For a
column x take the old prefix strictly before the **true** marker of
x. In the contraction by this prefix write t(C,x) for the number
of necessary parallel classes in C in the unique minimal support
of x. A class cannot cross cells, since it grounds together. Write

    m(C) = Σ_x t(C,x),        e = Σ_C (m(C) − 2|C|)₊.

There is a prediction with at most **2e membership errors** in
expected O(n) comparisons. In particular e = 0 gives an exact
expected linear comparison algorithm. The only input restriction
for that conclusion is the load bound per cell of the old scan.
The new scan need not have independent parallel classes.

There is also a joint optimisation. Write u(C,x) for the analogous
count just before the **old** marker of x. Thus u ≤ t. For any set
D of columns define

    m_D(C) = Σ_{x outside D} t(C,x) + Σ_{x in D} u(C,x)
    cost(D) = 2 rank(D) + Σ_C (m_D(C) − 2|C|)₊.

We compute a forced set Z below. Our actual error guarantee is

    min_{D containing Z} cost(D) ≤ 2e.

For example, if delaying one column removes an overload in a
thousand cells we can pay for that column once, provided Z requires
no other delays. The optimum uses unweighted enumeration. The
comparison bound says nothing about the expense of that enumeration.

## One projection per cell

Let A be the old winning basis. In M/(B−C) the old free basis A_C
consists precisely of the |C|−1 merges inside C and its grounding
event g. Use copies for contracted rows when needed. Indeed at any
old prefix, contracting all rows outside C simply kills the other
cells' classes. The rank on the surviving rows of C loses one at
each of those merges and at g, and nowhere else. The rows span so
these drops are exactly the projected greedy choices.

All these bases can be found together in expected O(n) comparisons.
Use the [parallel table tree](../projections/PARALLEL_TREE.md) for
A and B, adding a root loop. Every old rank increase grounds or
merges classes. The tree has one edge per date in A. Group rows by
the last date in their fundamental supports on A. An edge at a
grounding date belongs to that date's cell. Every other edge joins
two rows in its own cell. This identifies the partition of A into
the sets A_C. The algorithm need not learn a merge order.

At any old prefix the minimal support of x in this projection
is exactly the C part of the full support. To check this take one
representative per surviving nonloop class as a basis in the prefix
quotient. Contracting all representatives outside C just removes
them from a fundamental support. Thus local representatives found
independently can be united into a global minimal support. This
step also applies to x outside A.

The old load is especially simple. For x outside A_C it is zero.
Each merge column needs two classes and a grounding column needs
one. Hence

    Σ_x u(C,x) = 2(|C|−1) + [g is a column].

The spare capacity s(C) is one or two. The real demand for it
is the sum of the increments t(C,x)−u(C,x).

## Finding the requests

Testing all pairs (C,x) separately might be quadratic. Fix a
constant b ≥ 2. For each x outside A_C form its fundamental support
S(C,x) on A_C in the projection, by rank queries alone. Then

    t(C,x) > 0  iff  some a in S(C,x) is later than the true x.

Indeed the corresponding earlier A_C prefix spans the projection
of the old prefix. For these nonlocal x, equality with a marker of
A_C cannot occur.

For every date a in A_C nominate the b cheapest columns outside
A_C with a in S(C,x), or all if fewer. Use b batches of shared
minima across **all** dates in **all** cells. For C retain these
nominees and its local columns in A_C. There are at most (b+1)|C|
retained requests there.

For each column collect the union of S(C,x) over cells where it
was not retained. One shared maximum per column and a comparison
to its true marker identify the columns with some missed positive
request. Put them in Z. There is no need to learn which cells were
missed. At any such miss at least two distinct earlier nonlocal
columns have positive requests there, by the nominations at the
witnessing date.

## Bounded local queries recover unbounded supports

Run [sparse search](../exchanges/RANK_SPARSE.md) separately in
each projection with dates A_C reversed and endpoints C. Its
prefix hypothesis follows from the projection argument above.
There are O(|C|) targets per call. Use budgets zero through four,
comparing the returned thresholds to the true marker. This gives
minimal supports whenever t(C,x) ≤ 4. Add to Z every column with
a retained request exceeding four. For old supports we only need
to query the local columns and budgets up to two. Summing over
cells costs expected O(n).

Now every x outside Z has its full true-marker support, and
every x has its old support. No total-width assumption was used.
For each D containing Z put its members at their old markers
and the rest at their true markers. The selected supports and
their loads are known, so we can minimise cost(D) for free.

## Why we need no global support verification

Run the [peeling plan](POOLED_ROWS.md#why-the-counts-can-be-pooled)
for that order. The old prefix used for each support consists of
earlier events in the chosen order. It supplies both spanning and
recovery of each endpoint. Neither the peeling plan nor the forest
algorithm needs the identities of those predecessors.

In more detail, the argument certifying a leaf pivot only uses
that the earlier events exist and avoid that leaf as in the pooled
proof. After all pivots contract the overloaded rows as there.
Remove contracted labels from supports. Transfer dropped rows to
singletons on surviving members of their cells, or empty supports
if the representative was contracted. For every remaining label,
both its spanning relation and the reverse relations recovering
each remaining endpoint survive contraction. **Skip the optional
shrinking step.** The [transposed proof](TRANSPOSE_FOREST.md)
uses only these two directions. Empty supports give losers.
For singletons the row and column have the same closure over
earlier events, even when both are already spanned. For larger
supports the local rank argument uses spanning, and peeling a
forest uses recovery. Thus the same two forest calls work without
asking which of the old dates precede each marker.

The plan misses at most the residual excess from the optimum of
the chosen order. True winners outside D remain winners in that
order by diminishing returns. At most rank(D) true winners can
disappear, and the same number enter. This proves the cost bound.

## One bill

Charge each member of Z to one witnessing cell. In C let l be the
number so charged and v the sum of all increments. Passing to D=Z
leaves at most v−l increments. Whenever l > 0 we also have

    v ≥ l + s(C).

If a charged column has local size at least five its own increment
is at least three, leaving two units over its charge. Otherwise
all charges here are misses. The earliest two nonlocal columns
with positive requests cannot be misses here. They contribute
two further units. This proves the inequality in both cases.

Consequently

    2l + (v−l−s(C))₊ ≤ 2(v−s(C))₊.

Sum and use rank(Z) ≤ |Z|. This proves the claimed 2e bound.
With H = 1 + log* n and F = H log₂(2H), the
[general solver](../general/FUTURE_TREES.md) and
[repair calculation](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
give exact optimisation in expected O(n + min cost(D) F log₂(2F))
comparisons. The minimum here is over D containing Z.

## Example and obstruction

Take disjoint sets of arbitrarily many unit rows and add one
binary sum of all rows in each set. Put the sums first. Under
the third deadline a sum merges the last two rows of its set.
The remaining rows have singleton cells. Every cell meets the
budget while each sum needs its entire set at its true marker.
One can take direct sums with the [high individual load family](POOLED_ROWS.md#a-family-with-large-individual-loads).
The example separates the bounds at this reference, without
suggesting these direct sums are hard to optimise otherwise.

Balanced uniform matroids with outsiders first still have a large
charge. In general the prediction improves when conflicts across
many cells are explained by a small-rank set of delayed columns.
A way to choose a reference and old order always achieving this
remains open.

## Checks

[Lean](../../LinearMatroid/CellScreen.lean) proves the local
support identity given the basis subset test, the missed-date
witness implication and the combined excess bill. The screening
algorithm and composition are written proofs. The
[prototype](../../scripts/cell_screen.py) uses the rank-only
sparse solver and omits global predecessor lists. Its
[checker](../../scripts/check_cell_screen.py) starts with an
explicit old greedy scan and compares the assembled supports,
intermediate winner subset and error bounds to direct rank tests
on 400 binary and 400 Vámos orders. Separate tests cover a column
of width 128 and a local overflow. The extrema oracles use scans.
