# One comparison per outsider transfers every prefix bound

[One comparison per outsider](ANCHOR_RADIUS.md) attains the exact minimax error even against predictors given all slots among sorted anchors.

[Choosing the priorities](SLOT_PRIORITY.md) lets us charge only errors
active at each prefix. Reproducing fixed-priority tests on unsorted
anchors can require Ω(n log n) comparisons even with constant error.

Let C be a sorted subset of the n labels of an arbitrary matroid.
Write U for the other labels. A slot t is the gap after exactly t
labels of C, including the end gaps. We minimise in strict order.

**Application.** In the original comparison poset P choose any subset
C of width w. Let h be the height of the remaining labels in the
original induced order. Write s for the maximum size of a
[switchable antichain](../lower-bounds/SWING.md), or just the maximum inside U,
tested in the full instance. Exact optimisation takes

    O(n (1 + log₂(w+1) + hs))

expected additional comparisons on every input. Arbitrary comparisons
between the two sets are allowed. Merge a cover of C by w chains,
then use the construction below. We can even charge just |C| for
the logarithmic term. This subsumes the [one-chain argument](SWING_BRIDGE.md).

The height in the statement matters. Merging two chains and taking
transitive closure can turn an antichain of outsiders into a long
chain. For example, know aᵢ < xᵢ < bᵢ and the separate orders of
the a's and b's. If the merge alternates a₁,b₁,a₂,b₂,…, the x's
become totally ordered. The proof uses their original height one.

## Local problems

For each x in U let [l(x),u(x)] be its possible slot interval from
the merged chain and P. The last required predecessor in C gives the
lower bound, and the first required successor gives the upper bound.
Equivalently use the induced constraints of the closed merged order.
For slot t define

* Fₜ consists of the first t chain labels and all outsiders with u < t.
* Aₜ consists of the outsiders with l ≤ t ≤ u.
* Nₜ is the restriction to Aₜ after contracting Fₜ.

Every true prefix S containing exactly t chain labels has the form
Fₜ ∪ X with X ⊆ Aₜ. Fix **one** public priority order of U. Use greedy
in this order in every Nₜ, obtaining Wₜ. This is all uncharged work.

**Transfer theorem.** At most |U| additional comparisons construct
one basis B of the full matroid such that simultaneously at every
true prefix S = Fₜ ∪ X,

    r(S) − |B ∩ S| ≤ r_{Nₜ}(X) − |Wₜ ∩ X|.                 (1)

The comparisons can all be chosen before seeing any of their answers.
The theorem itself needs no bound on height or switches.

## One test, two possible placements

As long as x is active its membership in Wₜ can change only from
winning to losing. The rank test for x uses the context

    Fₜ ∪ {y in Aₜ earlier than x in public priority}.

These sets grow with t. When an earlier active label expires it joins
Fₜ. Diminishing returns proves monotonicity. So there is an index kₓ
such that x wins precisely in its active slots t < kₓ.

Ask whether x wins in its **actual slot**, without learning that slot.
For a nonconstant test compare x to the kₓ-th chain label, indexed
from one. A yes places x in slot l(x) of a reference order, marked
early. A no places x in slot u(x), marked late. Use all early labels
before all late labels in each slot, breaking ties arbitrarily.
Take B by greedy in this reference order. Only the chain order and
these placements matter. We need no assumption that the reference
respects comparisons among outsiders.

## Why one basis works at all prefixes

Let R be the reference prefix in slot t just after its early labels
and before its late labels. Then R = Fₜ ∪ Y where Y consists of the
currently active labels marked early. There are two useful signs.

* If x is in Y minus X, its actual slot is at least t. It won there,
  so it also wins at t.
* If x is in X minus Y, its actual slot is at most t. It lost there,
  so it also loses at t.

Hence |Wₜ ∩ Y| − |Wₜ ∩ X| = |Y minus X|. Also
r(R) ≥ r(Fₜ) + |Wₜ ∩ Y| by local independence. Because B fills R
to rank, passing from R to S can lose at most |Y minus X| of its
labels. Thus

    |B ∩ S| ≥ r(R) − |Y minus X| ≥ r(Fₜ) + |Wₜ ∩ X|.

Subtract from r(S) to obtain (1). The proof also works with any
independent Wₜ whose bits decrease on each activity interval.

## Applying the switch bound

Order U in h antichain layers of the **original** poset restricted to U.
Use this order for public priority. In Aₜ keep just the original induced
comparisons. Both Fₜ and Fₜ ∪ Aₜ are ideals of the merged transcript.
Any extension on Aₜ of the original constraints can be put as a
block between them. Indeed a new relation through the chain between
two active labels would require one to precede a chain member that
the other must follow, which is impossible at a common slot. Or
check the original arcs directly and keep the merged order on C.

Thus a switch in Nₜ lifts to one on the full ground set, keeping the
two exterior orders fixed. X is an ideal of the local comparison order.
The [layer inequality](SWING_LAYERS.md) gives the right side of (1)
at most hs. Apply [prefix repair](../repair/PREFIX_REPAIR.md) once to B.
There is no summation over slots in the maximum deficit. In particular
there is no cost for running separate comparison solvers on overlapping
active sets.

More locally, charge a prefix only the sum over the layers of the
switch budgets inside Aₜ on that layer. Empty layers cost zero.
The expected comparison bound after merging is O(n plus the sum of
these charges over true prefixes), by the area version of prefix repair.
A different public priority can be used whenever it gives a better
bound on the local deficits. It must be shared across the slots unless
one checks monotonicity separately.

## Verification scope

[Lean](../../LinearMatroid/SlotTransfer.lean) proves monotonicity, threshold
existence, both signs and the transfer inequality. In the formal
inequality W consists of Wₜ together with a basis of Fₜ. Then the
local bound includes the forced rank and independence on R is exactly
what is needed. For the context definition encode chain label i by
l = i, u = i−1, so it is forced from slot i on and never active.
The construction of the reference order, the lift to the full
instance and the comparison account are written arguments.

[The finite check](../../scripts/check_slot_transfer.py) runs from
`python3 scripts/check_swing.py`. It enumerates all choices of C on every
compatible order of the fixtures, computes thresholds from the public
data, tests them against the prices and checks both inequalities at
every nonempty prefix. Its exhaustive enumeration does not implement
the fast extrema routines used by prefix repair.
