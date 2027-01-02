# Delay a flat of columns

Suppose a few columns overload many cells. The first nominations
in [cell screening](CELL_SCREEN.md) can all go to these same
columns. That forces us to delay other columns that would fit
perfectly well together. We can compete with the best choice of
delays in hindsight, even when it has small rank and large size.

## Result

Minimise on n labels with a reference basis B of r rows. All other
labels are columns. Use the solved delayed order of
[cell screening](CELL_SCREEN.md#result), for example the third
deadline order. Condition on this choice. In each grounding cell C,
write t(C,x) and u(C,x) for the numbers of necessary row classes
for column x at its true and delayed markers respectively, measured
against the old scan. Put

    v(C,x) = t(C,x) − u(C,x) ≥ 0,
    s(C) = 2|C| − Σ_x u(C,x) ∈ {1,2}.

A delay set D is feasible if Σ_{x outside D} v(C,x) ≤ s(C)
for every C. All columns together are feasible to delay.
Choose any known matroid N on the columns and put

    h = min { rank_N(D) : D feasible }.

For integer Q ≥ 1 we find a feasible D and the exact minimum basis
G_D with just D delayed, with

    E rank_N(D) ≤ h + 2r/Q,
    expected comparisons O(n + Qh).

The algorithm need not know h. Costs include an expected linear
old solve. Rank queries and enumerating subsets are free. For the
original matroid M restricted to columns, the true minimum G obeys

    G − D ⊆ G_D,       |G △ G_D| ≤ 2 rank_M(D).

Indeed each label outside D has only lost predecessors, and at most
rank_M(D) winners belong to D. For the free matroid N the first
inclusion certifies at least n−r−|D| specific losers.

## Sample comparisons, close their columns

Each cell has |C| local dates A_C partitioning the old optimum.
For x outside A_C propose one edge (x,a) for each date a in its
fundamental support on A_C after contracting B−C. Call it active
if the true x precedes the old a. By the
[projection test](CELL_SCREEN.md#finding-the-requests), a nonlocal
request has v = t > 0 exactly when some such edge is active.

Fix an optimal hidden delay set H. At most two columns outside H
can have positive nonlocal requests in any one cell. Hence at most
**2r active edges outside H** exist, even if there are quadratically
many proposals. This bound counts dates, including repeated hits
on one column.

1. Independently sample every proposed edge with probability 1/Q.
   Mark columns with any sampled active edge. One batch of old
   maxima over sampled neighbours and one comparison per nonempty
   set suffice. Let Z be the N-closure of the marked columns.
2. On proposals outside Z guess that the old date precedes the
   true column. Use [graph correction](../batches/BUCKET_GRAPH.md)
   to learn all exceptions. Use separate old and true marker
   copies with public tie rules. Each marker comparison costs
   O(1) original comparisons for the third deadline construction.
3. Retain all local requests plus the nonlocal requests witnessed
   by exceptions. Recover old supports everywhere and true supports
   outside Z as in [bounded local queries](CELL_SCREEN.md#bounded-local-queries-recover-unbounded-supports).
   A request exceeding four classes forces its column into D since
   u ≤ 2 and s ≤ 2. Treat other omitted nonlocal requests outside Z
   as zero. No true support inside Z is needed.
4. Enumerate a least N-rank feasible D containing Z. All its
   constraints are now known. The [pooled solve](CELL_SCREEN.md#why-we-need-no-global-support-verification)
   has zero residual excess, so returns G_D exactly.

The set H ∪ Z is feasible by monotonicity. Its rank exceeds h by
at most the number of sampled active edges outside H. Taking
expectations proves the delay bound.

For the work bound, list the active edges on H in any fixed order.
Scan their coins, counting a trial only if its column is still
outside the span of earlier sampled columns. This decision precedes
the coin. Each counted head raises rank by one, so there are at
most h. The expected number of counted tails is Q−1 times the
expected number of counted heads. Every edge on H still outside Z
was a counted tail. Thus the number W of exceptions in step 2 has

    E W ≤ 2r + (Q−1)h.

This argument uses the original independent coins even though the
algorithm only asks for maxima. Graph correction with fresh randomness
costs expected O(n + W) conditional on the sample. There are at most
r + W retained requests. [Sparse search](../exchanges/RANK_SPARSE.md)
at fixed budgets costs expected O(l + j) for l rows and j requests,
including threshold comparisons. Sum over the cells and take expectations.

More generally the sampling argument applies to any public comparison
graph with errors grouped by one endpoint. If deleting a hidden set
of centres of rank h leaves w errors, closing the sampled centres
leaves at most w + (Q−1)h errors in expectation and increases the
rank of the hidden solution by at most w/Q in expectation.

## Consequences

* With N from M take F = (1 + log* n) log₂(2(1 + log* n)) and
  Q = ⌈F log₂(2F)⌉. The [general rate](../general/FUTURE_TREES.md)
  and [repair bound](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
  give exact optimisation in expected **O(n + Qh)** comparisons.
  In particular h = O(n/Q) suffices for linear comparisons.
  For any D with residual excess e_D we can delay at most e_D
  additional columns to restore feasibility, choosing a positive
  increment in an overloaded cell each time. Thus h is at most
  the minimum of rank_M(D) + e_D over *all* sets D.
* With free N suppose some δn columns can jointly move to their
  true positions within the budgets. Take Q ≥ 4/δ. In expected
  linear comparisons we certify at least δn/2 losers in expectation.
  Retry to get δn/4 on a single run with constant expected attempts,
  since the number certified is at most n. Applying this on the
  dual with reversed prices would give winners on the primal.
  By [the five-base reduction](../prediction/WIDE_CAP.md), it would
  suffice to find such a cheap reference and old order on those
  dual instances. Choosing them remains open. In a uniform matroid
  of rank r ≥ 5 with all columns first, the third deadline delays
  every column past at least one row. The first r−2 rows ground
  separately. Each sees every advanced column, so at most two
  can advance at this reference.

## A rank-one obstruction to fixed nominations

Use binary unit rows. Take k common rows and k+1 private pairs.
Make b ≥ 3 identical bad columns summing all common rows and pair
zero. Good column i sums common row i and pair i. Order the bad
columns first, then the good columns, common rows, and private rows.

The third deadline puts each column just after its last common row.
The common rows ground separately and each private pair merges
before its rows arrive. In the true-marker test the old prefix is
empty for every column. Delaying all bad copies leaves one good
request per common row and two endpoints per private pair, including
the old merge of pair zero. This is feasible and has rank one.
No delays would overload every common row. But b nominations at
each common date all go to the bad copies, forcing all k independent
good columns to delay in the earlier method. This separates the
screening rules at a fixed reference. Parallel copies themselves
are easy to simplify.

## Checks

[Lean](../../LinearMatroid/FlatScreen.lean) proves the residual
sampling inequality by summing over all tapes, allowing repeated
columns. The composition above is a written proof.
[The implementation](../../scripts/cell_screen.py) takes a graph
correction oracle. [The checker](../../scripts/check_flat_screen.py)
uses scans for it and the extrema, compares against exhaustive
feasible delays on 400 binary and Vámos orders and tests the
separation for k from two through eight.
