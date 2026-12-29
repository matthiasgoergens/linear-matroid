# Charge only outsiders that beat an exchangeable row

The [outsider span](OUTSIDER_SPAN.md) preserves a choice between
contracting each outsider and keeping it in a smaller problem.
On disjoint parallel pairs, its price cutoff alone can charge for
almost every outsider even though none can beat its partner.
Here we recover **every row** on that example with just one group.

We use the same objective on arbitrary matroids. An edge from x
outside the basis B to b in B is a hit if x can replace b and is
cheaper. Write N(S) for all outsiders hitting at least one row in S.
We may already know some hit edges, for example from a previous
comparison pass. Designate any such edges as public. All other hits
count as hidden, even if their directions happen to be known.
Write N₀ and N₁ for the corresponding neighbourhoods, public and
hidden respectively.

## A simultaneous search

As before take any groups G ⊆ B, allowing different bases and
overlaps, of total size V. Give each group a partition into pieces.
These may be individual rows, or entire batches that would be
expensive to exclude one row at a time.

For each group take a prefix of its rows, omit up to d pieces from
that prefix to give A, then choose **any** S ⊆ A. Put

    X = N₁(A) ∪ N₀(S).

Choose Y ⊆ X to keep. The local problem contracts B − S and X − Y
and uses S ∪ Y as its ground set. These ground sets must be disjoint
across groups. Maximise the sum of

    |S| − 2 rank_{M/(B−S)}(X − Y) − |Y|.                     (1)

Skipping any group is allowed. Both the prefix and the omissions
may be chosen in hindsight. Only S uses the benefit term.

**Theorem.** At integer resolution t ≥ 1, expected

    O(n log₂(2 + t(d+1)V/n))

comparisons suffice to specify an auxiliary matroid whose winners
are true winners and whose twice-rank minus size is within V/t
of the best sum, or better. Preparation costs extra. If prefixes
must be whole groups, drop t from the bound and there is **no
additive error**. The algorithm need not know the graph of hits.

This strengthens the benchmark of OUTSIDER_SPAN. Take the prefix
ending at the last selected row, with no omissions. X now contains
only some of the outsiders formerly charged. Deleting the others
from both the contracted and the paid lists cannot lower (1).

### Why all local winners lift

The only new issue is an omitted outsider x. Since X contains N(S),
every member of its fundamental support belonging to S is cheaper
than x. All remaining support rows are contracted. So at the local
test of any label dearer than x, the omitted x is already spanned.
This argument also works for the tests of paid outsiders. Thus
every earlier global label is spanned at each test. The argument
does not require the rows of S to win in a prefix or even to win
at all.

### Recovering the choices

First fix one prefix in each group. Use cells (x,b) for feasible
exchanges there, excluding designated public hits. A cell is true
when x is cheaper. Map a set of cells to its set of outsider labels
and evaluate the capped function

    f(U) = min_{T ⊆ U} 2 rank_{M/(B−G)}(T) + |U − T|.

The cell function is submodular by monotonicity and submodularity
of f. Zero marginal gives a closure of height at most 2|G|.
Treat all cells incident with the same piece as one deletion group.
The [deletion span](../batches/DELETION_SPAN.md) gives a single
report spanning after every d deletions. Intersect these closure
operators across the requests, so their height bounds add even
with repeated cells. For each possible A we can now recover a
set H ⊆ N₁(A) with f(H) = f(N₁(A)).

Choose S only now. Adding the known set N₀(S) to both sides
preserves equality by diminishing returns. Thus H ∪ N₀(S) is a
valid capped report for X. Apply the greatest-minimiser rule
and [simultaneous equality](OUTSIDER_SPAN.md#one-report-for-every-decision-about-the-rows).
The paid set can only shrink, so joint optimisation by unweighted
search works even with conflicts across different groups. The local
minor returned by this rule contracts the reported unpaid labels.
They span any additional unpaid members of X over the forced rows.

Finally use the same t chunk boundaries per group as in
OUTSIDER_SPAN. Round a benchmark prefix down, keeping its omitted
pieces and dropping selected rows beyond the new boundary.
Both neighbourhoods can only shrink. Drop any paid labels no
longer needed. The contracted outsiders are now a subset of the
old ones and the forced rows a superset. Thus the only possible
loss comes from the dropped benefit, less than |G|/t per group.
This proves the bound.

## A different kind of exception per outsider

For one group G = B we can make the **d dearest feasible partners**
of every outsider public whenever they are hits. This uses
[batched selection](../batches/BATCH_SELECTION.md) on at most dn
requested partners and a [comparison graph](../batches/BUCKET_GRAPH.md)
of at most dn edges, hence expected O(n log₂(2+d)) comparisons.
Use the whole group and no piece deletions. Hidden hits at x exist
exactly when x has more than d hits.

Consequently we compete **without additive error** with (1) using
the true X = N(S) for any S such that every outsider missing S has
at most d hits in total. Indeed all its hits are then public, so
it drops out of X. One may drop arbitrarily many rows of B and
the bound on hits need only hold at outsiders that escape entirely.
There is no private-degree lower bound on discarded rows. Compare
[private-neighbour sampling](../certificates/DENSE_RANK_COVER.md)
and [improving paths](../rivals/IMPROVING_PATHS.md), which address
different types of exceptions.

There is a quantitative extension. Put E = {x outside N(S) with
more than d hits}. Relative to a benchmark with contracted outsiders
T = N(S) − Y, we lose at most

    min_{J ⊆ E} |E − J| + 2 rank_{M/((B−S) ∪ T)}(J).

Just contract J as well and keep the rest in this single problem.
For instance any number of such exceptions in the existing closure
costs nothing. Large ranks of missed high-degree outsiders remain
an obstacle to competing with arbitrary S at linear cost.

## Checks

[OutsiderSpan.lean](../../LinearMatroid/OutsiderSpan.lean) also
verifies adding late public hits and the rank step for skipping an
already spanned column. The algorithm and neighbourhood arguments
are written proofs. [check_exchange_span.py](../../scripts/check_exchange_span.py)
exhausts all matroids through four labels, bases, orders, groups,
public hit subsets, masks A and subsets S. It checks 181,701 report
cases and 274,101 local problems for correct lifting.
