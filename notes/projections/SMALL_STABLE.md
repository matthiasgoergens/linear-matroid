# Find every small stable pivot batch in one deterministic pass

[Even deciding coverage](STABLE_BARRIER.md) by small stable batches can cost a sort on a graph with a known optimum. Extra batch capacity helps on this example.

Fix a basis B on n elements, with outsider set X. Minimise with
strict prices. A [stable batch](../exchanges/STABLE_PIVOTS.md) is a
pair of sets A ⊆ B and C ⊆ X that can be removed by a sequence of
reciprocal improving pivots. Its rows A are global losers and its
outsiders C are global winners. Batches are closed under union.

**Theorem.** For t ≥ 1, find **all** stable batches with at most t
pivots, in deterministic worst-case

    O(n + w log₂(w+1))

weight comparisons. Here w is the sum of the sizes of the two
[projection unions](BATCH_REPAIR.md) on the actual order. There is
no condition on restrictions or other orders. Neither union size
is input. As usual unweighted search and output can be exponential.

Take the union of the batches found. We may settle both sides
permanently. Even if we just swap them into B, the deficit at
**every** price prefix drops by t or to zero, whichever comes first.
This strengthens the earlier randomised batch repair both in cost
and in what we learn about the individual changes.

## Why the two sorted lists suffice

For A ⊆ B let f(A) be the outsiders elected after contracting B−A
and allowing X and A to compete. For C ⊆ X let g(C) be the rows
displaced by optimising on B ∪ C. Equivalently g is the corresponding
outsider map in the reversed dual with reference X. The stable tests
are precisely

    f(A) = C,       g(C) = A.

For every A of size at most t contract B−A and solve on **X alone**.
Let U be the union of all answers. Do the reversed dual construction
on B alone to get V. These are fixed families, so [the sorted union
algorithm](../general/SPAN_FORECAST.md#shared-keys-and-several-queries)
finds U and V in the stated deterministic bound. Reverse the second
list and merge the two in at most w more comparisons.

Restoring A to its projection preserves every rejection on X.
Indeed each rejected element was already spanned by cheaper elements
and the contractions. Hence f(A) ⊆ U, and running greedy on U ∪ A
instead of X ∪ A gives the entire same answer. Dually g(C) ⊆ V
and only V ∪ C is needed for that scan.

It follows that every stable pair of the desired size has A ⊆ V and
C ⊆ U. Enumerate the A's in V, compute C = f(A) and check g(C) = A
using just the merged list. The projected rank is |A| so |C| ≤ t.
This recovers every such pair, including the empty pair. The same
argument works with arbitrary public families of allowed A's and
C's, checking the second family membership before computing g.

## How much did we settle?

Use the [dependency order](../exchanges/STABLE_PIVOTS.md#the-dependency-order)
on the improving dots of the [rank profile](../exchanges/RANK_PROFILE.md).
Stable batches are exactly its ideals. Our union therefore settles
precisely the dots whose principal ideal has size at most t, counting
the dot itself. We need neither the order nor the original matching
as input. One can also recover the settled matching by running the
legal pivots in the stable local minor on the sorted endpoints.

At a price cut, the old deficit counts improving intervals crossing
the cut. This set is an ideal because predecessors contain the interval.
The first min(t,deficit) elements in any linear extension of this
ideal form a stable batch in the original order. Removing the union
therefore removes at least that many crossings. Unremoved dots are
unchanged by [stable elimination](../exchanges/STABLE_PIVOTS.md#exactly-the-legal-batches).

In particular put a equal to the largest principal ideal size, zero
if there are no improving dots. We have a ≤ k for maximum prefix
deficit k, by cutting inside the interval of the dot. At t ≥ a
the pass gives the exact answer. For arbitrarily many independent
parallel pairs with all outsiders cheaper, k can be the whole rank
although a = 1. In that example w can be n and the sorted lists
would be an unnecessary expense.

## Exact optimisation without knowing a

Let P be the [maximum paired minor size](PAIR_PROJECTION.md) in pairs,
computable structurally. Then w ≤ min(n,2tP). If P = 0 the basis
is unique. Otherwise we obtain a deterministic exact bound

    O(n + m log₂(m+1)),       m = min(n, (a+1)P).

To recognise completion, on the residual minor do a singleton pass.
A nonempty residual improving profile always has a reciprocal
improving pivot. The singleton pass on this minor costs at most
O(n + P log₂(P+1)) by minor monotonicity. The remaining reference
rows are a basis there by stability. This check does not have to
reuse the original merged list.

Start with t = max(1, floor(n/(P ceil(log₂(n+1))))) and double t
on the **original** input until the check succeeds. Cap at n.
If the initial t already suffices the cost is as stated. Otherwise
every subsequent t has tP log₂(n+1) at least n up to a constant.
For n ≥ 2 this also gives log₂(1+tP) = Ω(log₂(n+1)).
The uncapped budgets grow geometrically and there is no need for
another pass once 2tP ≥ n, since at that point sorting outright fits
the budget. In case the initial threshold itself triggers this sort,
n = O(P) or n is bounded. The last attempted t is at most twice a
when there is a retry. This proves the bound, including verification.

Consequently (a+1)P = O(n/log n) suffices for deterministic linear
comparisons. For k ≥ 1 this improves the earlier sufficient condition
kP = O(n/(log n log log n)) and also allows a much smaller a than k.
For the [random binary width example](PROJECTION_WIDTH.md#one-bound-uniform-over-all-orders)
one can instead use t of order n/(log n log log n) for a linear
deterministic pass. Both union sizes are then O(n/log n) on the
promised matrices. This last guarantee concerns the pass alone.

## Checks

[SmallStable.lean](../../LinearMatroid/SmallStable.lean) proves
restoration from a covering pool directly from rank axioms and the
two-sided screening equivalence. The sorted-list cost, the ideal
argument and adaptive budgeting above are written proofs.
[The checker](../../scripts/check_small_stable.py) compares restricted
and full tests, stable unions, certified memberships and simultaneous
prefix progress on 3,920 batches. It uses direct scans to construct
the sorted pools on binary presentations and the Vámos matroid.
