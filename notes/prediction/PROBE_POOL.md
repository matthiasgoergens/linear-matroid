# Choose the inspected labels before learning any anchor prices

[Prescribed anchors](ANCHOR_BARRIER.md) give a sharp quadratic pool bound
and cubic one-round bound over a field at the minimum anchor count.

Take two proposed bases at exchange distance d > 2k. We want to
rule out at least one of them as being within k exchanges of the
minimum basis. The [earlier fixed inspection set](DUEL_SAMPLE.md)
grew with d even for fixed k. The [reserve split](RESERVE_SPLIT.md)
uses very few comparisons, but picks the outsiders after seeing
the anchors. We can remove the dependence on d from the set of
**all possible comparison endpoints**.

**Theorem.** Put m = 4k+1. For d ≥ m take any m anchors on one
difference side. Before receiving any comparisons choose a pool
on the opposite side of size at most

* m(2^m + m 2^(m−1)) in any matroid,
* m² in a matroid representable over a field, including binary
  and graphic matroids.

The anchors and pool suffice. After sorting the anchors we need at
most m further comparisons, each between an anchor and a distinct
pool label. The same pool supports every possible anchor order.
For 2k < d < m just sort both difference sides together. Thus the
deterministic cost is O((k+1) log(2+k)) with a fixed inspection set.
Unweighted search is free. In particular, we could ask **all** anchor
pairs and anchor-to-pool pairs in one nonadaptive round, for O((k+1)³)
comparisons in the represented case.

At the heart of this argument is a stronger task. Preserve the
entire coloured greedy answer and a way to realise it from the
pool. The quadratic bound for that task is sharp up to a constant
even over the binary field. [Translation matchings](SHIFT_POOL.md) now exclude
linear-sized fixed pools even for the original exact decision problem
with prescribed anchors.

## A one-round prediction from a menu

Let a public list of L bases contain at least one within k exchanges
of the truth. Ask the nonadaptive questions above for every pair at
distance greater than 2k in parallel. Remove all refuted candidates.
The good one survives and the survivors have diameter at most 2k,
so any survivor misses at most 3k winners. In particular **one round**
and O(n) comparisons suffice for prediction when L²(k+1)³ = O(n)
over a field, or for L = O(√n) at any fixed k on arbitrary matroids.
At fixed k, [repair](../repair/REPAIR.md) then gives exact expected
linear comparisons with additional adaptive rounds. The
[adaptive tournament](DUEL_BATCH.md) handles larger lists.
The missing step for general optimisation is obtaining useful menus
or reusing questions across many more pairs.

## What the pool must preserve

Contract the common part and delete everything outside the union.
Both errors can only go down by [local completion](LOCAL_LIST.md).
In the reduced rank-d matroid M the two disjoint bases are Y ∪ Z and
X, with Y the m anchors. Write F for red winners and H for blue
winners on the two copies of Y in the
[coloured union](RESERVE_SPLIT.md#an-auxiliary-optimum-in-place-of-sorting).
Use cheap-first order with red first at each key. A full coloured
basis means |F|+|H| = m and a witness J ⊆ X with

    (X−J) ∪ F and Z ∪ J ∪ H both bases of M.                 (1)

In particular |J| = |F| ≤ m. Restricting J to a pool P is itself
a matroid construction. In the union put X−P exclusively in red,
keep P available in both colours and Z exclusively in blue. Contract
X ∪ Z as before. Rank is still m by taking all anchors blue.

For the true coloured greedy answer, **any** witness in (1) gives
the reserve split of the original problem. In particular |J| ≥ m/2.
For x in J compare x with the last anchor in its fundamental circuit
over (X−J) ∪ F. The circuit contains an anchor since X is independent.
By the [transfer inequalities](RESERVE_SPLIT.md#local-search), each
cheaper reply charges a distinct error at Y ∪ Z and each dearer reply
one at X. With at least 2k+1 replies one proposal is refuted.
Even if both are bad, every refutation is valid.

## Save just the prefix ranks

List all sets of coloured copies that can be a prefix. There are
2^m sets containing both copies of a subset, and m 2^(m−1) more
with an additional single red copy. For each choose one full basis
maximising its intersection with that prefix and keep all outsiders
in one witness J. This choice requires no prices. The restricted
union has the same rank on every listed prefix, since the maximising
basis is still feasible and ranks cannot increase. Thus every greedy
increment agrees on every permitted order, giving the first bound.

## Preserve even the bases that would never be greedy

A second proof gives a polynomial bound over a field. The two
rank-m matroids to use on X ∪ Y are

    U = M/Z,         V = M*/Z.

Indeed the complement of the red basis in (1) is Z ∪ J ∪ (Y−F).
So for a fixed coloured basis the **same** J must extend H to a
basis of U and Y−F to a basis of V.

Keep a pool hitting every nonempty set of outsiders simultaneously
outside a flat of U and a flat of V. This is precisely the diagonal
case of [rectangle preservation](../batches/RECTANGLE_SPAN.md).
To replace x in J outside the pool, take the closures of

    H ∪ (J−x) in U,        (Y−F) ∪ (J−x) in V.

Since x escapes both, some pool member does too. It is unused and
can replace x in both bases. Repeat. This works for every coloured
basis, irrespective of order.

Over one field retain outsiders indexing a basis of the span of
the tensors uₓ ⊗ vₓ of their two columns. There are at most m².
Linear forms separating an escaping column from each respective
flat give a product form witnessing that at least one retained
outsider also escapes. Duality and contraction preserve the field.
No representation need be supplied, since we can search for the
smallest pool passing the flat tests. Without a field the rectangle
argument gives binom(2m,m)−1, also an option for small m.

## Why preserving the coloured answers can cost quadratic space

Partition Y into S and T as evenly as possible, with m ≥ 2.
Make outsiders indexed by a diagonal edge i → i at every anchor,
plus **two** edges i → j for each i in S and j in T. Put
d = m + 2|S||T|. We realise U and V so that an outsider's columns
are the unit vectors of its tail and head respectively, and the
anchors are the identity on both shores.

Here is an explicit binary representation. Use Y ∪ Z as the d
identity columns, with Z indexed by the off-diagonal edges. In the
outsider matrix W put the tail incidences in the top m rows.
In the row for edge e ending at j put ones at e and at the diagonal
edge of j, zero elsewhere. Let B be the d by m head incidence matrix.
Then W B is the first m identity columns by cancellation in pairs.
The bottom rows are independent by their off-diagonal entries,
and the product proves independence of the top rows modulo the
bottom ones. Hence W is invertible. Contracting Z gives the claimed
tail columns. In the dual with identity on Y ∪ Z the outsider
matrix is the inverse transpose of W, so the first m rows give
exactly the head columns.

Now (1) requires a matching covering exactly Y−H at its tails
and F at its heads. At a source i the copy count is one minus
the number of used off-diagonal edges leaving it, and at a target
j it is one plus the number entering. This follows by counting
one minus tail incidence plus head incidence. Every unused vertex
can take its diagonal to obtain a single red copy.

Fix any i → j across the partition. Order the anchors as

    S−i,  j,  i,  T−j.

All initial sources can and therefore do take red. This forbids
any outgoing off-diagonal edge there. The target j can take both
copies using i → j and all unaffected diagonals, so it does.
Consequently **every** witness uses an edge in this particular
parallel pair. Varying i,j forces at least |S||T| distinct pool
members, even if we preserve only the greedy outputs with red first.

The example also explains why this is a limited lower bound.
For any split the diagonal edges alone suffice to produce the
all-red basis. Dropping every off-diagonal edge can change the
greedy answer, but the pool question for duels asks only for
enough reliable comparisons.

## Checks

[Lean](../../LinearMatroid/ProbePool.lean) proves the rank-based pool
existence with the recursive rectangle bound, simultaneous replacement
for arbitrary starting masks, and the final vote count. It uses
[the rectangle height lemma](../../LinearMatroid/RectangleSpan.lean).
The coloured reduction, prefix argument and field results above
are written proofs. [Small tests](../../scripts/check_probe_pool.py)
check all coloured bases for the flat pool and all anchor orders for
the prefix pool on 797 test tables across the three runs.
They also check the matrix product and enumerate matching witnesses
on balanced examples up to ten anchors.
