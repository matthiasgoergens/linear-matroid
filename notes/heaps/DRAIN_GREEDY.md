# Near-sort first, then run matroid greedy

[Learning which groups compete](../layouts/RIVAL_DRAIN.md) finds an order with
few disjoint improving exchanges across each boundary when one exists.
It allows separate unordered drains or exact local solvers.

Fix a strict order and minimise. Separate the information in a global
drain from the extra information obtained by scheduling heap operations
around the matroid. All results below use the public reports alone.
Internal comparisons of a particular implementation can tell us more.

## A global guarantee for every matroid

Insert all n labels. Let R_i be the union of the first i report batches,
with R_0 empty. Let P_i be the true i cheapest labels. Assume

    P_i ⊆ R_i,       |R_i| ≤ i + e.

Flatten first reports, breaking ties within each batch arbitrarily.
Run ordinary greedy in that order, giving a basis H. Let G be the
true minimum basis. Then simultaneously for all i,

    0 ≤ |G ∩ P_i| − |H ∩ P_i| ≤ |R_i| − i ≤ e.

Indeed greedy has picked rank(R_i) labels by the end of batch i.
At most |R_i|−i of those lie outside P_i, while rank(R_i) is at least
rank(P_i) = |G ∩ P_i|. Independence gives the other inequality.
This also applies to any prefix of the flattened order containing P_i,
using that prefix's excess. For numerical weights summing against
successive gaps gives cost(H) − cost(G) ≤ e(max w − min w).
The deficit guarantee needs no numerical operations.

For an arbitrary proposed order the same proof with its first i labels
Q_i gives deficit at most |P_i − Q_i|, since rank(P_i ∩ Q_i) is at
least rank(P_i) − |P_i − Q_i|. If the only guarantee is I inversions,
then |P_i − Q_i|² ≤ I since every extra crosses every missing label.
Absolute displacement d gives |P_i − Q_i| ≤ d. These variants distinguish
the [different near-sorting specifications](SOFT_TWO.md#relation-to-near-sorting).
In particular the raw pop order of a raised-key heap and the first-report
order need not be the same.

[DrainGreedy.lean](../../LinearMatroid/DrainGreedy.lean) proves the additive
e upper bound from the actual Drain contract for every threshold, using
the comparison order for greedy. It does not assume a lifetime bound on
corruptions. The true threshold is a proof parameter, not a query.

## Sharp failure of membership, even for nested matroids

Take the staircase with capacity i on the first i pairs. Every label in
one pair is cheaper than every label in the next. The winner in each pair
is its cheaper member. Report both at step 2i−1, then nothing at step 2i.

The excess is at most **one**. The same transcript is valid for all
2^m orientations of the m pairs. No label's membership is certified.
For any fixed flattening choose the opposite orientation in each pair.
Greedy then has zero overlap with the optimum and maximum deficit one.
The flattened permutation also has absolute displacement one.

Under the batch contract alone even repeated adaptive subset drains can
hide the same orientations whenever every relevant call permits one
extra report. Process nonempty pair intersections in level order, using
one report and one empty step for a doubleton and a singleton step
otherwise. Reverse levels for a reversed-order query. Thus neither
direction distinguishes the partners. This applies to drains of the
original labels with all insertions up front. Exact small drains,
new comparisons, adaptive insertions and implementation-specific
information fall outside the obstruction. One comparison per pair
solves this example.

## Exact information in an unflattened drain

Write t for the first report of x. A strict hard order is compatible
with the contract precisely when the label in position i belongs to R_i
for all i. The size bounds already hold independently of the order.
Think of t as the earliest legal position of x.

**Forced winner.** Let j be the first index at or after t with
|R_j| = j. Then x wins for every compatible order iff adding x raises
rank over R_j minus x.

Every compatible prefix of length j is exactly R_j. Moreover x can
be put last in this prefix. Before t it is unavailable. From t through
j−1 there is at least one spare label, so we can always choose someone
else. At j choose x and finish arbitrarily from available labels.
Diminishing returns proves the test.

**Possible winner.** There is a compatible order in which x wins iff
there is a set A excluding x that does not span x and satisfies

    |A ∩ R_i| ≥ i    for all i < t.

Necessity follows by taking the labels actually preceding x. Conversely
choose an unused member of A ∩ R_i at each earlier step, then x at t.
It raises rank, and completion is always possible since |R_i| ≥ i.
Equivalently extend A to a hyperplane avoiding x. Its complementary
cocircuit D contains x and must satisfy

    |D ∩ R_i| ≤ |R_i| − i    for every i < t.

Thus the outstanding excess is exactly the budget for earlier reports
from a cocircuit witnessing x's possible victory. If there is no such
cocircuit, x is certainly rejected. The set version covers loops and
coloops directly. These tests require no further weight comparisons,
though unweighted search may be expensive. They concern the entire
contract-compatible family, not the exact image of a particular program.

[scripts/check_drain_greedy.py](../../scripts/check_drain_greedy.py) enumerates all five-label
report times up to relabelling and compares both tests to all compatible
orders on random binary matroids.

## What the shy-heap algorithm adds

There is a two-stage reformulation if the first stage may use the
unweighted operation sequence. Use the **deleted-set matroid** so that
delete-min is minimisation. Number successful deletion slots in time
order. On the entire ground set let M_i consist of the sets matchable
to the first i slots, with a label eligible if already inserted at that
slot. Future labels are loops. Its rank is i.

At each i the hard deletions H_i are the minimum basis of M_i.
An exchange proof fixes the earliest slot first. Move its cheapest
eligible label there. If that label was used later, move the displaced
one to that later slot, which still accepts it. If unused, replace the
displaced label. Repeat. The resulting optimal bases are nested.

1. **Produce reports.** Run the set-valued heap on the original insertion
   and deletion schedule. At step i its reports R_i cover H_i and have
   excess at most ε times the number of insertions so far.
2. **Use only the unweighted structure.** Flatten reports and append
   unreported labels. For each i, greedy on M_i in this order completes
   a basis inside R_i because H_i already spans it. That candidate differs
   from H_i in at most |R_i|−i labels on each side. More importantly,
   every label outside R_i is a certified nonmember of H_i. The candidate
   greedy scan can actually be omitted when only this certificate is needed.

At the final slot take the certified survivors. Repeat with the
complementary reversed schedule to certify deletions. Apply the two
fixings and recurse on at most 2εn labels as in [HEAPS.md](HEAPS.md).
The membership guarantee comes from covering a matroid optimum at each
slot. A static global drain instead covers a uniform-matroid optimum at
each slot. The staircase separates these two specifications.

For upper laminar quotas, schedule slots bottom-up at the quota nodes,
allowing a slot to use any descendant label. Earlier eligible sets are
either disjoint from or contained in later ones. The same exchange
proof works since a later slot using the chosen label necessarily
contains the earlier slot's entire eligible set. Pool first reports
across the active heaps. The covering argument requires the corresponding
meld guarantee, as in [UPPER.md](UPPER.md). A single-queue API alone
does not supply meld. Dual closure is also not automatic for laminar
matroids. For a genuinely static alternative the [existing batch
algorithm](SOFT_TWO.md) drains separate arrival batches and uses
representatives, recursive optimisation and extra comparison scans.

## A general target

For any matroid the rank-i truncations give a sequence whose minimum
bases are the first i greedy winners. Can we produce nested reports
covering those winners with small excess, without sorting them?
Stopping at full rank would give a one-sided certificate. This may
ask for more than needed. The scheduling formulation permits a different
sequence of matroids ending at the target, so the final basis need not
be revealed in its internal weight order. Finding useful such sequences
outside laminar slot systems is a separate algorithmic problem.

The transcript characterisation, examples and scheduling reduction
above are written proofs. No general linear solver follows from the
global deficit bound alone.

[Local repair](../certificates/LOCAL_REPAIR.md) uses fundamental cocircuit minima to
resolve the staircase and measures residual rank by duplicate choices.
