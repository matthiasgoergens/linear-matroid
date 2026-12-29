# When two drops really do mean two copies

[Exact merging by marginal drops](DROP_MERGE.md) gives expected
O(n H log₂²(2HD)) comparisons for arbitrary submodular greedy
increments, with H = 1 + log* n and at most D ≥ 1 strict drops
per key along any chain. This avoids a dependence on copy counts.

Let f be a grouped rank on u keys. Use any known comparison order P.
A legal context for x is a prefix ideal at which x is available.
Suppose f_x decreases strictly at most twice along any nested chain
of such contexts. Write H_x,L_x for its maximum and minimum, and
C_x=H_x−L_x. They are attained at the smallest and largest legal
contexts (the strict predecessors, and the complement of x and
its successors).

**Theorem.** If all C_x are equal, an exact auxiliary matroid on
at most 2u copies suffices. More generally, call a legal square
S,x,y defective when its positive transfer

    w = f_x(S) − f_x(S+y) = f_y(S) − f_y(S+x)

equals exactly one of C_x,C_y. If there are d distinct unordered
pairs witnessing defects, d direct comparisons followed by one
ordinary solve on at most 2u copies suffice. Neither bound depends
on the number of different transfer amounts.

This is a [helper](COUNT_COVER.md), so its answer alone together
with the transcript determines the full target vector. In contrast
[drop counters](DROP_CODE.md) need no alignment to give a short
description. The [slope obstruction](SLOPE_GAP.md) shows that the
difference can be unbounded even for weighted selection.

## Proof

Compare the d pairs, close transitively, and **keep the original
endpoints**. Every remaining legal square was legal before and
has no defect. Use the following marginal for the helper:

    0 at L_x, 2 at H_x if different, 1 everywhere in between.

Two comparable interior values must agree. Otherwise adjoining
the extreme contexts gives three strict drops. Hence the new
marginal is nonincreasing and drops strictly exactly where the
old one does on nested contexts. Across a square it drops by
zero if w=0, two if w=C_x>0, and one otherwise on a positive
transfer. This is identical at both ends by absence of defects.

Thus the new increments integrate to a well-defined g on ideals.
Sum along any legal order of an ideal. Adjacent legal swaps connect
the orders and preserve the sum. Diminishing returns implies
submodularity by adding a set difference in a common order.
Use the [ideal extension](COUNT_COVER.md#optimising-the-helper)
with two copies per key. Its greedy counts are the new increments.
The nested ambiguity test in that note now gives exact recovery,
even if many incomparable contexts have different interior values.
In fact the two vectors induce identical partitions of legal orders
since the new value is a function of the old one.

One can also solve other auxiliary matroids first, provided their
positive squares cover the defects. Given each greedy vector, its
compatible orders are exactly the extensions of its tight-set
requirements by the [tight-set characterisation](JOINT_FOREST.md#finding-the-components-without-the-order).
Add those requirements to P. A surviving defective square would
permit both adjacent orders with the same auxiliary answers, which
a positive square forbids. For instance defects confined to t
prefix sizes can be handled by selecting the corresponding t cuts:
for size j use uniform rank j+1, with deterministic linear selection
per cut. Compare the cheaper bound with d.

## A sufficient condition for the main problem

In the [proxy reduction](COUNT_COVER.md#target-for-general-optimisation),
it now suffices to get at most n/16 proxy keys with these two-drop
chains and O(n) defective pairs, retaining the n/32 expected error
budget. The helper costs at most n/8. The order and grouping may
be chosen adaptively. No such preparation for arbitrary inputs
has been established.

[Lean](../../LinearMatroid/TwoDrops.lean) proves the change formula,
alignment for uniform ranges, the square identity and integration
on ideals given bounds and the comparable-interior condition.
[SwapComponents](../../LinearMatroid/SwapComponents.lean) now exposes
the general integration lemma. The copy construction and comparison
cost here are written arguments.
