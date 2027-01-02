# Two support occurrences per row, averaged over a class

[Screening by grounding class](CELL_SCREEN.md) removes the fixed column width limit and jointly charges delayed columns and remaining excess.

The [transposed forest solver](TRANSPOSE_FOREST.md) allows each row
to occur in two nonsingleton supports. A delayed scan lets us pool
that allowance across all rows that become parallel before grounding.
We can use the [rank-only sparse search](../exchanges/RANK_SPARSE.md)
even when the order we want to solve has large circuits on the rows.

## Statement

Minimise on an arbitrary matroid with basis B of rows. Other labels
are columns. Start with a solved old order in which columns may have
been delayed, rows stay at their true positions, and at every old
prefix the surviving row classes are independent after contracting
the prefix and taking one representative per nonloop parallel class.

For instance delay each column to just after the third most expensive
row in its fundamental support if this moves it later. At most two
support rows remain later. Use [two forests](PREDECESSOR_FOREST.md)
to solve this old order. Shared extrema find the dates in expected
linear comparisons. This is the minimising version of the
[third deadline](../exchanges/THIRD_DEADLINE.md), without tie recovery.

A row's grounding event is the first old event after which the row
is spanned. Partition B by equal grounding event into cells C.
Fix k ≥ 2. For each column x look at the old prefix strictly before
its **true** position. The support of x in the remaining independent
parallel classes is unique. If its size exceeds k, put x in L and
extend its prefix just until the size drops to at most k. This
happens before its own old event. Choose one representative from
each required class at the resulting prefix, giving T(x).

Count all column occurrences, including singleton supports, and set

    m(C) = Σ_x |T(x) ∩ C|,    e = Σ_C max(0, m(C) − 2|C|).

**The counts do not depend on the representatives.** A nonloop
parallel class stays together until it is grounded. Every such
class lies entirely in one C.

In expected O_k(n) comparisons we produce a membership mask with
at most

    2 rank(L) + e

errors. If L is empty this is a subset of the actual winners,
missing at most e. In particular we get an **exact linear comparison
algorithm** when both charges vanish. There is no bound on the
number of occurrences of an individual row. No new prefix
independence hypothesis is required after moving the columns.

With H = 1 + log* n and F = H log₂(2H), the
[repair calculation](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
and [general bound](../general/FUTURE_TREES.md) give an exact answer
in expected O_k(n + (rank(L)+e) F log₂(2F)) comparisons.
All structural operations are free.

## The intermediate order and its certificates

Put each event at its true position unless in L, in which case put
it immediately after the old event that first makes its support
small enough. Break simultaneous moves by true order. Think of old
events as fixed markers, even when the corresponding labels move.
Use true positions as markers too, identifying a stationary event
with its marker. This defines comparisons using a constant number
of original comparisons, without locating any true marker in a
sorted list. In particular a delayed old event tied to a row occurs
after the row. Every event moves weakly earlier from its old marker.
Thus every label in the chosen old prefix of x is earlier than x
in the intermediate order. Outside L the true order is preserved.

Let A be the old winning basis. In reverse old order use A as dates
in sparse search. The old winning prefix spans the full old prefix.
Apply the search for budgets zero through k and compare the returned
thresholds to the true markers. For an overflow use the earliest
working marker for budget k and the smallest budget working there.
The change in support can only occur at an A date. Take the returned
representatives for the minimum working budget. As in the
[forced basis test](../exchanges/DEADLINE_PROBE.md#three-batches-of-minima),
forcing these representatives into A supplies a concrete subset
D(x) of the chosen prefix with

    x ∈ cl(D(x) ∪ T(x)).

The support is minimal even over the entire chosen prefix. In
particular each b in it is recoverable from x, D(x) and the other
support rows. This statement survives contracting arbitrary labels.

For each b the last member of its fundamental support on A is its
grounding event g. Obtain these by shared maxima. Before g, the
members of C are all parallel nonloops, since contracting just g
grounds all of them. Every row of C arrives at or after g. Thus
if b leaves the row basis we can give it a singleton support on
**any** surviving c in its cell. A certificate consists of the
union of the A-supports of b and c with g removed. Indeed both
exchange with g over that union. All these predecessors are
strictly earlier than b even if b is itself g.

## Why the counts can be pooled

Within each C, look at the old events merging two nonloop classes
that end in C. They are columns, since inserting a row grounds a
class. They form a binary history on the members of C. For every
such event x its chosen prefix is no later than the old prefix
immediately before x. The support T(x) meets **both** merging
classes. Otherwise the same explanation at the later prefix
would omit one of the two necessary classes. It may touch many
other rows too.

Choose one such pair per merge. They give a spanning tree of C
with distinct column labels, and no label serves two trees.
Every tree label occurs before all rows of its cell in the
intermediate order. We never have to learn the trees.

Repeat the following operation while possible. In a cell with at
least two remaining rows find a row b named by just one remaining
column x. Contract x, remove b from the row basis and keep b as a
column with the singleton certificate above. Ignore these new
singleton columns in the counts, always pointing them at a
surviving row of their own cell.

In the hidden tree b must be a leaf and x its edge. Deleting this
leaf preserves a tree on what remains. Other trees are untouched.
Thus no nontrivial cell has a row of degree zero. The operation
removes at least two occurrences from its own cell, and can only
decrease other counts. In particular its positive excess never
increases. The entire plan can be computed on the original T sets
by unweighted search, without shrinking them. Removed rows occur
in no remaining original support.

**Why x wins.** In the current contraction let S be the current
basis without b. Every event earlier than x is spanned by S.
Induct along that prefix. Row b has not arrived, other original
columns avoid b, and all predecessors needed are already spanned.
Transferred rows from this cell are later than x. Transfers from
other cells use their own surviving representatives. The recovery
certificate for b now shows that S+x spans b. Since S alone does
not, x raises rank even over S and therefore wins. Contracting it
preserves the rest of the greedy answer and leaves S as basis.

## Finish

When peeling stops every nontrivial cell has minimum remaining
degree two. Each row of degree above two spends at least one unit
of remaining excess. The same bound holds on a one-row cell directly.
Contract the rows occurring in more than two remaining nonsingleton
supports, at most e rows. Omit contracted labels from predecessors
and supports and shrink supports by rank tests. Add the transferred
singleton certificates, shrinking them too. Now use transposed
forests. Return the free winners together with all the pivot
columns, excluding the forcibly contracted rows.

By diminishing returns the free winners are intermediate winners.
The only shortfall is the number of forced rows, by basis size.
Finally every true winner outside L still wins in the intermediate
order, since its predecessors can only decrease. Hence at most
rank(L) true winners are lost in that order and the same number
are gained. This proves the mask bound.

## A family with large individual loads

Over the binary field take any simple graph. Give each vertex v a
centre row cᵥ, each incidence ve a private row bᵥₑ, and each edge e
one shared row zₑ. Add a column

    xᵥₑ = cᵥ + bᵥₑ + zₑ

per incidence. Put all columns first, then the shared rows, then
the other rows, with arbitrary internal orders. The third deadline
delays each column to just after its shared row. It then merges
the private row into its centre's class. For k = 3 all columns
return to their true positions with their original triple supports.
Each centre has its full graph degree. Its cell has degree sum
twice the graph degree on one more row than that degree. Each
shared row is a singleton cell of load two. Both charges vanish.
Neither the displayed support sizes nor individual centre loads
meet the original two-forest tests for high-degree graphs. The
example illustrates the criterion, with no claim of hardness.

## Scope

[Lean](../../LinearMatroid/PooledRows.lean) checks the pivot given
the earlier scan invariant, the excess decrease and the final
overload bound. The merge-tree argument and the assembly with the
two comparison algorithms are written proofs. The
[implementation](../../scripts/pooled_rows.py) takes supports and
predecessors as input. The [checker](../../scripts/check_pooled_rows.py)
uses explicit old prefixes in place of sparse search. It checks
the winner subset, exact shortfall and prediction bound on 3,000
binary instances and 3,000 Vámos orders. Its scans do not realise
the comparison bound.

For a balanced uniform matroid with every outsider first and
rank much larger than k, all outsiders initially need the whole
basis. The first charge alone can be linear. The theorem does
not guarantee a good prediction in general.
