# Discovering supports along arbitrarily long predecessor chains

A single known earlier column can stand for an arbitrarily long
history. We can discover two-row explanations using that column even
if the explanations only exist in an unknown quotient. The step that
makes this work is to contract **all** rows in a short failed search.
Only the proof needs to know which row helped.

## Theorem

Use a basis B of a matroid M as rows. All other labels are columns.
Minimise in a strict price order. Write Lₓ for the cheaper rows of
column x. Supply a pool Dₓ of columns certified cheaper than x,
possibly empty. Choosing B and certifying the pools costs extra.

Suppose a quotient N of M loses at most d ranks. This means every
spanning relation persists and r(M) − r(N) ≤ d. Assume in N that

    r(Dₓ | Lₓ) ≤ s,      x ∈ cl(Lₓ ∪ Dₓ ∪ Tₓ)

for some pair or smaller set Tₓ of rows, for each x. Here
r(U | V) = r(U ∪ V) − r(V). Only the bounds and public data above
are needed. N, Lₓ and Tₓ can depend on the full unknown order.

**For fixed d and s exact optimisation costs expected O(n)
additional comparisons.** The guarantee is for each input order,
with unweighted work free. The algorithm always returns a correct
answer or reports failure and cannot fail under the promise.

In particular s = 1 allows one certified parent per column at any
depth. A public menu of c possible parents can be compared against
each column and all earlier ones included with s = c. Even a large
pool is allowed when most of its rank is already in the cheaper rows.

The discovery theorem below allows **any** public downward-closed
family of acceptable row sets per column, of maximum size k, provided
Tₓ is acceptable. For example, allow subsets of the bags of a public
bounded-width row decomposition. This too gives expected linear
comparisons for fixed parameters, by the [support sweep](../exchanges/SUPPORT_SWEEP.md).
For arbitrary pairs no decomposition is needed. For k ≥ 3 the result
does not discover a common unknown decomposition as in the
[hidden sweep](../exchanges/HIDDEN_SWEEP.md), which assumes short
preliminary explanations by rows alone.

## The search

Keep contracted columns A and contracted rows Z, both initially
empty. At a given round let R = B − Z. Pending columns x have pools

    Pₓ = Dₓ ∪ ⋃_{a in A} Dₐ.

The union is available because only failures continue to the next
round and we pivot on the cheapest failure. Thus every earlier pivot
and its pool precede every pending column. Query all pending x for
an acceptable support in R over A ∪ Z ∪ Pₓ ∪ Lₓ in M.

* On success, save the support and the certified cheaper labels used
  by the query. Retire x. These certificates persist through all
  subsequent contractions, dropping contracted labels everywhere.
* If any queries fail, take the cheapest failed x. Add x to A, add
  the entire row list Qₓ from its query to Z and retire x. Repeat
  with the other failures.

There are at most **d(k+1) pivots**. We prove this after specifying
the query. No guessing of alternate runs is needed.

## Query with a small active rank

Contract A ∪ Z ∪ Pₓ in M and restrict to R plus x. In the dual of
this matroid let Y = R − Lₓ be the expensive rows. A set U ⊆ Y
works exactly when x raises dual rank over Y − U, by the dual rank
formula. The dual rank of Y is

    |Y| + r_M(Z ∪ Lₓ ∪ A ∪ Pₓ ∪ {x}) − |B|
      = r_M(A ∪ Pₓ ∪ {x} | Z ∪ Lₓ)
      ≤ (|A|+1)(s+1) + d.

Indeed B is independent. Each pool costs at most s over Z ∪ Lₓ
in N by diminishing returns since Lₐ ⊆ Lₓ for a previous pivot a.
Each pivot and x cost at most one each. Moving to M costs at most
d in total by monotonicity of the rank difference. **Only the dual
rank on Y matters**, even if the whole dual has large rank.

Use K = (d+1)k. Take K+1 disjoint successive bases of Y in the
dual, removing each basis before taking the next. Write Qₓ for
their union. To grow a layer take the dearest remaining row outside
its span. If absent or cheaper than x, finish the layer, certifying
all remaining rows outside the span cheaper in the latter case.
Batch all these requests across columns by
[set maxima](../../THEORY.md#verification-and-sampling). The size
of Qₓ and number of batches are bounded by constants from the
display above. Cap both loops and the number of pivots by their
proved bounds, reporting failure on overflow.

For every U ⊆ Y of size at most K one layer avoids U. It spans every
row of Y outside Qₓ. Hence Y − U and Qₓ − U have identical dual
closure. The same holds if we enlarge Y by all rows not certified
cheap, since each such extra row lay in the span of that untouched
layer at its end. In particular whenever U works, **U ∩ Qₓ works
using just certified cheaper rows**. Search all acceptable subsets
of Qₓ by rank tests. This is the [hidden frame query](HIDDEN_FRAME.md)
with a larger background and a bound on its active rank.

## Why failures stop

Fix the hidden explanations, dropping cheap rows. In the proof only,
maintain a set H of rows from explanations of previously charged
pivots, omitting rows already contracted. Initially H is empty.
At a failed pivot x put

    V = A ∪ Z ∪ Pₓ ∪ Lₓ,        W = V ∪ Tₓ ∪ H.

There are two possibilities.

1. **Rank charge.** If x raises M-rank over W it spends one unit
   of defect, since it is spanned in N. Add Tₓ to H.
2. **Row removal.** Otherwise (Tₓ ∪ H) − V works. Through a proposed
   (d+1)st charge this support has size at most K. The query therefore
   found a list Qₓ containing a working subset of Tₓ ∪ H. If Qₓ
   missed H this subset would be acceptable by downward closure,
   contradicting failure. At least one outstanding row is removed.

In both cases remove the newly contracted rows from H. At the next
pivot the new V includes the previous V and pivot x. Indeed the pools
are carried forward, pivot prices increase and all contractions stay
in force. Thus between successive rank charges the next W contains
the last charged W plus its pivot, even when rows move from H to Z.
The defect r_M − r_N is nondecreasing and bounded by d, so there
are at most d charges. Each supplies at most k rows, giving at most
dk row removals in the second case. This proves the bound.

## Finishing

In M/(A ∪ Z) the remaining rows R span. The saved explanations give
the [two-forest algorithm](PREDECESSOR_FOREST.md) a list of size
at most |R| containing the entire optimum. For the public bag variant
use the support sweep instead. The list exceeds rank by at most |A|.
Solve its reversed dual by repeated extrema, then lift the winners
and complete in M with at most |A|+|Z| cheapest rank increases.
The lift follows because contraction only makes a greedy test harder.
All these costs are expected linear for fixed parameters.

## Two examples

**Why count row removals?** In binary dimension 16 take unit rows,
u all ones and columns u+e₁+e₂ and u+e₃+e₄, in that order before
all rows, then rows in increasing index. Take empty pools. Quotient
by u gives d = 1, k = 2. The first query fails and its five layers
remove the last five rows. The second column still needs four rows
modulo the first, since its two possible expressions on the remaining
rows have sizes nine and four. This failure incurs no second unit of
defect. Its list catches the hidden rows from the first column.

**Why allow long chains?** Take binary unit rows and columns xᵢ equal
to the sum of the first i rows. Place the columns in increasing index
before the rows. Give each xᵢ its immediate predecessor if present.
One row now suffices everywhere. Yet for any fixed h and d, no quotient
losing at most d ranks gives h-row explanations without predecessors
for all sufficiently long chains at this reference.

Indeed split the rows into consecutive blocks of length 2h+1, ignoring
a short tail. Each row of a block is recoverable from the others and
the two endpoint prefix sums (use zero at the start). This persists
in the quotient. Substituting the two alleged explanations leaves
at least one row of the block absent from both. That row belongs to
a row circuit of size at most 4h+1. The union of such circuits has
size at most (4h+1)d by the [dual layer bound](../exchanges/HIDDEN_SWEEP.md#two-facts-about-layers).
The distinct blocks violate this for large enough dimension. This
separates the promises, without claiming the example itself is hard.

## Verification

[PoolPivot.lean](../../LinearMatroid/PoolPivot.lean) verifies the
dual test with an untouched layer, the progress dichotomy, accumulation of
rank charges, the run bound and dual-rank arithmetic. The query,
algorithm assembly and examples are written proofs. The
[checker](../../scripts/check_pool_pivot.py) runs the two-endpoint
procedure through final completion, replacing batched maxima with
scans. It compares with ordinary greedy on binary examples and
quotients of the Vámos matroid.
