# Exactly when the two-outsider test misses

Use a reference basis B and a strict cheap-first order. At each actual
price prefix P form the matroid on **only the cheap outsiders**

    N(P) = (M / (B ∩ P)) | (P − B).

Let c count nonloop parallel classes and define

    d(P) = c(N(P)) − rank(N(P)).

This is the nullity after simplification. It starts and ends at zero.
Run [two-outsider rejection](CLASS_SELECTION.md). A loser is detected
when it can be spanned by cheaper rows and cheaper outsiders using
at most two outsiders, counting the tested label if it is an outsider.
The [union algorithm](TABLE_ROUTE.md) in the reversed dual finds all
these rejections in expected linear comparisons.

**Identity.** The missed losers are exactly the steps increasing d.
Every increase is one. Thus the total positive variation is the number
missed. If we select the cheapest r survivors, the number of mistakes
on each side is exactly the positive variation through the selection
cutoff. Every greedy winner survives, so each selected loser displaces
one winner. All statements hold for arbitrary matroids.

* On inserting an outsider the class count rises by one precisely
  when it is neither a loop nor parallel to a preceding nonloop.
  A winner always does this and also raises rank. A loser does it
  exactly when the test misses.
* On contracting a row the rank of the outsiders drops by one just
  when this row loses. Classes can merge or vanish but never split.
  Their count drops just when some singleton or pair loses rank,
  equivalently when such a set spans the row over the previous rows.
  Indeed, absent a disappearing class or merger all singleton and
  pair ranks are unchanged. Thus a missed loser raises d by one.

Run the same algorithm in the reversed dual with the complementary
basis. If the two positive variations are v and w, we can delete all
detected losers and contract all detected winners. **Exactly v+w labels
remain**, with rank w and corank v. The residual instance can be solved
by the [general algorithm](../general/FLOOD.md) at expected cost O((v+w)L(v+w)),
where L(m) = (1+log* m) log₂²(2+2log* m) for m positive. No variation
or price prefix has to be computed.

## A hidden layout with room for one exchange

Here is a sufficient condition for zero misses that tolerates dense
improving exchanges. Assume some layout takes B by greedy. At every
layout gap split rows into earlier R and later L. For every price
prefix P require

    r((B ∩ P) ∪ L ∪ Y) − r((B ∩ P) ∪ L) ≤ 1,

where Y consists of cheap outsiders on the later side of the gap.
It suffices that the [extremal release](../layouts/RELEASE_RANGE.md) at every
gap displaces at most one row. Indeed, contracting L and offering just
the later outsiders, the displayed gain counts the excess of cheap
greedy winners over cheap free rows, bounded by all outsider winners.

**Then the two-outsider test finds every loser in expected O(n)
comparisons.** We do not have to recover the layout. It can even
differ by price prefix. We only require the displayed rank condition
at the applicable prefix in each layout.

To see this, suppose N(P) has a circuit with at least three elements.
Take its last two labels y,x in layout order. At the gap immediately
before y all circuit members except x are spanned by R in M, since
layout greedy selects B and y is itself a rejected arrival. Modulo the
cheap rows, x is spanned there too by the circuit. Contracting L now
preserves ranks on this span because the remaining earlier and later
rows are disjoint parts of a basis in that contraction of cheap rows.
Thus y,x still have rank two, contradicting the displayed inequality.
Consequently the simplification is independent at every price prefix.

For example take rows e₁,…,eₘ and challengers xᵢ = e₁+…+eᵢ over
any field, all challengers cheaper than all rows. Interleave eᵢ,xᵢ.
Every crossing projection has rank at most one. Yet in **every**
B-greedy layout, just before the first of the last half of the
challengers, all first-half rows have appeared. The crossing improving
graph contains a complete bipartite graph with floor(m/2) vertices
per side. The [matching bound](../layouts/RIVAL_DRAIN.md) can be arbitrarily
large. The variation test also handles the parallel-copy example there.

## Checks

[Lean](../../LinearMatroid/ClassVariation.lean) proves the two transition
identities, class count invariance under permutation, equivalence to
the row pair tests, and zero defect from the local projection conditions
in `thin`. Its list runs in reverse layout order. The passage from a
layout to those conditions and the algorithmic applications are written
proofs. [Finite checks](../../scripts/check_class_selection.py) compare increases
step by step with the graphic algorithm, including Vámos examples.
