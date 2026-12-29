# Splitting and shared heap views

[A short adaptive sequence](../certificates/RANK_PILOT.md) of O(n/log n) set extrema costs expected linear comparisons and lets menu tests bound rank instead of counting competitors.

We only observe final label sets. The distinction that matters is whether
a view is specified by rank or by label.

## Splitting at rank one already costs sorting

Split off the smallest remaining label into a singleton. Pop that singleton
from the minimum end on odd steps and the maximum end on even steps. Repeat
on the remainder. Either end removes the same singleton. Only its final
classification records the choice of end. This fixed program uses at most
n−1 splits, since the last singleton needs no split. Equivalently allow
one final split leaving the empty heap.

The set of minimum pops is exactly the odd ranks. It has only about n
bits of output, but computing it forces a comparison tree to distinguish
all n! strict orders. Suppose two different orders p and q reach one leaf.
There is an adjacent pair in p that q reverses. That pair cannot have been
queried on the common path. Swapping it in p preserves every answer on
that path and changes the required output. This is impossible.

[OddRank.split_lower](../../LinearMatroid/OddRank.lean) proves
n! ≤ 2^depth for a correct deterministic comparison tree, using the sorted
list as the semantics of the split program. [OddRank.superlinear](../../LinearMatroid/OddRank.lean)
rules out each fixed linear bound on all sufficiently large even sizes.
The proof uses [order counting](../../LinearMatroid/OddPerm.lean),
[adjacent inversions](../../LinearMatroid/OddDescent.lean) and
[swaps](../../LinearMatroid/OddSwap.lean). It needs no lower bound on the number
of distinct output masks.

## Non-destructive meld with global deletion

Give each inserted occurrence a unique label. A handle has a fixed support
S. The global live set is L. Reading the handle means looking at S ∩ L.
Melding handles A and B creates a handle with support A ∪ B and preserves
both inputs. A successful pop of x removes x from L everywhere. An empty
pop does nothing. Overlapping views never duplicate a label.

This is snapshot membership with shared liveness. A future insertion can
produce a new handle. It does not retroactively add a member to old views.
For a fixed offline trace, later insertions can equivalently be present
from the start if earlier requests exclude them. We do not inspect pop
results to choose later operations.

For disjoint A and B, use only their union for a while and then return
to the two original handles. This implements unmeld. Keeping several
overlapping views simultaneously goes further. In particular, freely
reusing singleton handles lets us prebuild every desired subset by union.
Thus the unrestricted min-only version is exactly a list of predetermined
subset requests. For each request delete its cheapest live member.
A rank split cannot be assumed available in this model.

## A second evaluation order

Draw the incidence matrix with requests in chronological order down the
rows and labels in increasing priority order across the columns. Each
row takes the leftmost eligible unused column, if one exists. Equivalently
each column takes the earliest eligible unused row. The cheapest remaining
label must go to its first eligible request, as earlier requests cannot
touch it. If there is none it survives. Remove that label and its assigned
request, if any, and repeat.

[Shared.transpose](../../LinearMatroid/Shared.lean) proves equality of the
surviving lists for arbitrary request supports. This is an alternative
description, with no linear comparison bound yet. The input to both
evaluators is already in priority order. The open problem is to identify
the unmatched columns without sorting them.

## What breaks even in nested unmeld

* **Cardinality.** Pool singletons a and b, pop once, then pop from the
  original a handle. If a was cheaper, b survives. If b was cheaper,
  nothing survives. The possible survivor sets cannot all be bases of
  one matroid.
* **Optimality even without underflow.** Let A = {a,c}, B = {b} with
  a < b < c. Pop from their union, then from A. Both pops always succeed.
  Minimum pops remove a then c, leaving b. Arbitrary legal pops could
  remove b then a and leave c. In fact any singleton can survive, so the
  possible final sets here are the bases of a uniform matroid. The
  minimum-pop execution still fails to maximise survivor weight.

See [Shared.different_sizes and Shared.greedy_fails](../../LinearMatroid/Shared.lean).
The second example separates two questions. Which final sets are
attainable under arbitrary pops? How many comparisons are needed to
evaluate prescribed minimum pops? An answer to the first need not solve
the second. Neither example proves a superlinear bound for shared views.
