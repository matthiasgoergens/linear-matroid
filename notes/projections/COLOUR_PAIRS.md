# Recover hidden pivotal neighbours by random colouring

[Local rank decoding](PAIR_ATOMS.md) achieves linear comparisons for up to n/(F⁶ log²(2F)) unpaired labels.

[Pruning open wedges](PAIR_PRUNING.md) reduces the square-root rate to logarithmic with a smaller exception budget.

In any matroid designate disjoint consecutive pairs in the hidden
strict cheap-first order such that swapping either way changes greedy.
There are h unpaired labels. No pairs, locations or other advice are
given. All unweighted computation is free.

Put H = 1 + log* n, F = H ⌈log₂(2H)⌉². For integers k ≥ 1, m ≥ 3,
we obtain exact Las Vegas optimisation in expected

    O(n k + F (n/k + n/m + m k h))                              (1)

weight comparisons on every input. In particular at k and m of order
√F, the bound is O(n √F) whenever h ≤ n/F^(3/2). This improves on
the [general rate](../general/FUTURE_TREES.md) in this range.
The [sorted sample](../prediction/FLAG_SAMPLE.md) already gives
linear comparisons at h ≤ n/(F log²(2n)). The new algorithm tolerates
far more exceptions at the expense of a growing rate.

The main intermediate result may be more useful. For **any** colouring
with k colours, find the status of the monochromatic pairs and a graph
of maximum degree k−1 containing the bichromatic pairs, up to O(k h)
bad labels. If there are t monochromatic pairs this costs expected

    O(n + F (t + k h)).                                         (2)

In particular k of order F prepares a graph of degree O(F) using
expected linear comparisons when h ≤ n/F². None of the algorithms
needs h. The promise concerns actual consecutive pairs throughout.

## What a single release sees

Fix a set S of released labels. Use the [two-copy union](HALF_ELIMINATION.md#one-solve-on-the-exterior)
to reserve one copy of every label outside S before greedily scanning
both copies of each label in S. Finish the exterior copies in public
order. Let c be the resulting counts on **all** labels. Only the
middle scan costs comparisons.

Form an ideal doubled base z in hindsight. On a designated pair wholly
in S put 2 on the winner and 0 on the loser. On every other designated
pair put one each. On singletons put twice their actual winner bit.
This is the sum of the greedy basis and the basis flipping exactly
the latter pairs. Every prefix of whole pairs and singletons is tight
for z, meaning z(U) = 2r(U).

**Claim.** On S the total absolute deviation from z is at most h.
On all labels the sum of positive deviations is at most h.

First prescribe z on the frozen labels. The resulting counts on S
must agree with z. At each prefix of S ending on a whole block boundary
the witness attains the upper bound from that tight prefix with the
frozen counts fixed. Greedy maximises each such prefix. A prefix cutting
a fully released pair just after its winner also attains its bound,
since that pair was not flipped. These account for every released
prefix, including a lone released endpoint by taking its whole block.
Now change the prescription to all ones. At most h single-copy moves
are needed. Each replaces at most one winner by one other winner by
[reservation stability](HALF_ELIMINATION.md#two-facts-about-reservations).
This proves both estimates, including infeasible half reservations.

Forecast one on S. Total absolute error is at most h plus twice
the number of wholly released pairs. Use [sparse count repair](../repair/PRICE_ROUNDS.md)
on the middle minor. With S running over all colour classes this
gives (2).

## An atom locates the unseen endpoint

Call U tight when c(U) = 2r(U). Partition the labels into atoms by
identical membership in all tight sets. These are computed for free.
There exists an ordering of the atoms with tight prefixes, visiting
the released labels in their true order, at most one per atom.

Indeed for each released prefix J there is a tight set meeting S
exactly in J. Otherwise some earlier i in J can receive one unit
from a later j outside J. To see this, if every such pair is blocked,
for each i intersect tight sets containing i and excluding each j,
then take the union over i. Tight sets are closed under both operations.
A missing witness for i,j permits the transfer by integrality of all
slacks, including the singleton and complement constraints. The modified
counts colour into two bases by the union rank formula. They can keep
the very same winning copies outside S. This contradicts greedy at the
first changed released label. The empty and full prefixes are trivial.
Take successive unions to make the witnesses nested and refine to a
maximal chain. Each new layer is an atom, since a separating tight
set intersected with the upper cut and joined to the lower cut would
refine that step.

**At most 2h singly released pairs have endpoints in different atoms.**
Interleave the true block scan and the atom scan, tracking twice the
rank of the union so far. When a block enters, charge its fresh labels
their z counts. The increment is at most this much by diminishing
returns and tightness of the preceding whole blocks. For a singly
released pair with one endpoint already seen the increment is zero
since either endpoint spans the other locally. This saves one unit.
An atom step similarly charges fresh labels their c counts, using
tightness of its prefixes. In either case the already seen part of
the step has local doubled rank at least its mass by feasibility and
tightness of the previous prefix of that scan.

The total savings cannot exceed Σ(c−z)₊ ≤ h since every label pays
once and z totals twice the rank. Synchronise singly released pairs
just before the atom of their released endpoint. This catches every
partner in an earlier atom. Repeat just after, catching every partner
in a later atom. Both interleavings are legal by the released order.
No atom order is needed by the algorithm.

## Short lists and paths

Run the release separately on each colour. At x use its own colour's
counts. If its count is 2 or 0 retire it and predict in or out
respectively. Otherwise let x nominate all other labels in its atom.
Among unretired vertices keep only mutual nominations. A vertex can
be nominated by at most one label per other colour, since that
colour's atoms contain at most one released label each.

Except for O(k h) labels, retired guesses are correct and all remaining
labels are covered by true edges in this graph. Indeed charge both
ends of each pair affected by a wrong count or a failed atom test,
and all singletons. This proves the intermediate result.

Compare each graph edge. At each vertex keep the closest cheaper and
closest dearer neighbour by ordinary extrema scans, again requiring
mutual retention. True edges survive by consecutiveness. The remaining
graph consists of paths increasing in the actual order, including
isolated vertices. These steps cost O(n k) comparisons. For independent
uniform colours E t ≤ n/(2k).

## A few extra comparisons to determine parity

On paths shorter than m predict alternating bits starting with a
winner. This is correct throughout if every vertex is covered by a
true retained pair. Cut longer paths into intervals of lengths m
through 2m−1 by appending a short remainder. Choose three consecutive
vertices in each interval. Release the union of these triples in one
additional two-copy scan, using the [general solver](../general/FUTURE_TREES.md)
on O(n/m) labels at cost O(F n/m). Use the centre count to predict
its bit (break a tie arbitrarily) and alternate in both directions.

On a wholly covered interval the true bits alternate, even when a
pair crosses the interval boundary. The centre's partner is one of
its two neighbours and hence also released. The single-release claim
therefore bounds the number of such intervals with a wrong phase by h.
At most O(k h) intervals or short paths contain uncovered labels.
Together with retired errors this gives O(m k h) wrong bits. Repair
the predicted mask by sparse count repair with individual keys,
proving (1).

[Lean](../../LinearMatroid/ColourPairs.lean) checks the doubled-rank
sweep accounting, the local pair saving and uniqueness of alternating
phase. [Reservation stability](../../LinearMatroid/HalfElimination.lean)
is also checked. The atom, algorithm and complexity arguments are written
proofs.

## What remains expensive

At k and m of order F the preparation, phase scan and final repair
already fit a linear budget for h ≤ n/F³. The nearest-neighbour scan
can still cost O(n F). It suffices to retain the true consecutive
edges, up to O(n/F²) omissions, in a union of monotone paths in
expected linear comparisons. The graph comes with one partition
into atoms per colour. A general bounded-degree graph need not have
this extra structure.
