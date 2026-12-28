# One tall chain with arbitrary cross comparisons

[One test per outsider](SLOT_TRANSFER.md) transfers local prefix
bounds across a sorted subset, allowing several long chains and
arbitrary cross comparisons.

Let P be the known price order. Suppose deleting one known chain C
leaves height h in the induced order, retaining **all** comparisons
between remaining labels. With maximum simultaneous switch size s
we can find the exact optimum in

    O(n (1 + hs))

expected additional comparisons. There is no restriction on how many
other labels compare to C or on where those comparisons occur.
The [parallel component algorithm](SWING_CUT.md) allows many long
chains but uses separation. Here even one connected component of
arbitrary width is allowed. All structural searches are free.

## Make room for the chain

Number the chain from cheap to dear. For each outside label x with
both a predecessor and successor on C, take the **closed** interval
from its last chain predecessor to its first chain successor.
There are at most h pairwise disjoint intervals. Their labels, in
interval order, would form a chain outside C, since the right endpoint
of each precedes the next left endpoint.

Stab the intervals with at most h chain labels. Repeatedly use the
smallest remaining right endpoint and discard all intervals hit.
The intervals supplying these endpoints are pairwise disjoint.
Binary search for every outside label among the chosen pivots in
O(n log₂(2+h)) comparisons. Split the actual order at the pivots,
keeping each pivot as its own singleton. Solve each resulting gap
as a minor contracting all earlier labels and deleting all later ones.

Use just the induced original order within a gap. Every compatible
order there extends by fixing the exterior in its true order, so any
switch in the gap lifts to a switch in the original instance. Within
the gap no outsider has both a chain predecessor and a chain successor.
Indeed both nearest endpoints would lie in the gap with no pivot
between or at them.

Write E for outsiders in the gap without a chain predecessor, and
L for the other outsiders. E is an ideal. No member of L has a chain
successor. Hence the following reference order is legal.

1. Put E first in at most h antichain layers.
2. Take the remaining chain in this gap in its known order.
3. Put L last in at most h antichain layers.

Run greedy on this reference order to obtain B. Use a separate B in
each gap. The hidden order can interleave the three groups arbitrarily
subject to the known comparisons.

## A single charge for the entire middle

Fix any ideal S of the gap. At a reference prefix I measure

    f(I) = r(I) + r(S) − r(I ∪ S) − |B ∩ I ∩ S|.

It starts at zero and ends at the deficit r(S) − |B ∩ S|.
Each antichain layer increases f by at most s by the
[layer argument](SWING_LAYERS.md). For the entire middle, let I
and J be the reference prefixes immediately before and after it.
Put K = (S ∪ I) ∩ J. Since S takes an initial segment of the chain,
K is itself a reference prefix. Thus B is tight on both I and K,
which gives

    f(J) − f(I) = r(J) + r(S ∪ I) − r(S ∪ J) − r(K).

This is exactly the defect of the two ideals S ∪ I and J. Their
first difference is **S minus J**, contained entirely in L. By
[the height bound on one difference](SWING_CUT.md#a-cut-with-one-short-shore)
the defect is at most hs. The key is tightness at K. Without it
the displayed right side could underestimate the increase.

The final deficit is at most 3hs for every prefix, independently
of the chain length. Run [prefix repair](../repair/PREFIX_REPAIR.md) separately
in the gaps and sum their sizes. For s = 0 the singleton test solves
the whole problem without any pivots, and for h = 0 the order is known.

## More than one middle

The same argument applies to any reference order decomposed into
antichain layers and contiguous chains. For a chain ending at J one
can charge s times the height of S minus J. This can be capped by
the chain length using singleton steps. Thus even when no single chain
accounts for all the height, one may optimise the reference order by
the sum of these charges over actual prefixes, using the area version
of prefix repair. The algorithm needs neither the true prefixes nor
the attained cost to run a given reference order.

[Lean](../../LinearMatroid/SwingBridge.lean) proves the middle step with the
precise tightness hypothesis using the formal one-difference bound.
[The layer step](../../LinearMatroid/SwingLayers.lean) covers the other two
parts. The choice of pivots, projection and complexity are written
arguments.

[The geometry check](../../scripts/check_swing_geometry.py), run by
`python3 scripts/check_swing.py`, tries every nonempty chain on the small
fixtures, every gap produced by a compatible order, and every possible
price prefix in that gap. It checks the stabbing count, legality of
the reference order and the deficit bound. It also checks the
exceptional-vertex cut estimate for every cut and separator.
