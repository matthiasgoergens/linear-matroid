# One preparation with overlapping blocks on both sides

[Paired delays](PAIRED_DELAY.md) pay for unresolved keys by disagreement on one shared sample and improve the exponent for imperfect one-sided cutoffs.

[Downset replay](DOWNSET_REPLAY.md) removes the reverse cutoff family by recursing on fewer keys while keeping the original matroid and order promise.

A label can have several reasons to lose. For example an applicant
may be subject to several quotas. A useful simplification occurs if
each rejection can be explained by a group that sends no later
winner. We allow a different family for explaining acceptance.

## Result

Minimise in strict order on n labels of any matroid. Let P be a
transitively closed transcript of prior comparisons. Give two
families of blocks with g blocks in total and each label in at most
d blocks per family, for fixed d ≥ 1. For **every extension** of P:

* In the first family choose a prefix in each block in cheap-first
  order. Predict win if a label belongs to every incident prefix.
* In the second family do the same in dear-first order, predicting
  loss. These are the winners in the reversed dual.

Use the minimum total number of mistaken bits for these two tests
and let e be its maximum over extensions. Cutoffs and mistakes can
vary. Membership in every incident prefix is vacuous if none apply.

Put H = 1 + log* n, a = ceil(log₂(2H)). Exact optimisation takes
expected additional weight comparisons on every input bounded by

    O_d(n + g H a³ + e H² a⁴).

In particular g = O(n/(H a³)) and e = O(n/(H² a⁴)) suffice for
linear comparisons. No further preparation is needed on minors.
The algorithm uses no knowledge of e. For a partition one can
use the same blocks twice. This allows more blocks than
[stratified replay](STRATA_REPLAY.md), which tolerates more errors.

This is a sufficient condition. For instance the forward condition
holds without error for a presentation by upper quotas: when adding
a label violates a quota, no later winner can join that block.
The reverse condition needs its own justification. A presentation
by lower quotas on bases gives the analogous upper quotas on
complements when it specifies exactly the feasible complements
of the right size and these quotas describe their independent sets.
A forward presentation by itself need not give small reverse blocks.

## One pass

We prove a statement for **one** family. Maintain a growing
comparison transcript R extending P, and any active label set A
of size u. Work on the original matroid. For any integer D ≥ 1,
in one pass we propose a subset of active winners. There is a
proxy order extending R, with greedy basis W, such that

1. the expected number of unproposed members of W ∩ A is at most
   u/16 + O_d(Dg),
2. at most O_d(De) proposals are wrong **simultaneously as a bound
   for every extension of the updated transcript**. That is, each
   extension has at most that many errors, possibly on different
   labels.

Here and below expectations condition on the true input and all
history before this pass. Structural computation is free.

**Release times.** In each block divide its s active members into
at most K = 64d consecutive chunks of size ceil(s/K), shortening
the last. Skip empty blocks. Use linear selection and find the
maxima. Use positive even true prices w. Give each chunk after
the first a marker one unit after the preceding chunk maximum.
Independently sample active labels at rate 1/D, giving each such
label its own true price as an additional marker. Take the largest
marker at each label, default zero, then the maximum in each
closed R-downset, obtaining t. Sort conceptually by t with fixed
tie order extending R. This extends R, and t ≤ w. Compute W in
this order. Use R from the start of the pass, and log the actual
comparisons for later passes.

**Requests.** Every x in W ∩ A requests a later winner from each
incident block. In each chunk divide the active W members arbitrarily
into disjoint full groups of c = 64dD candidates, ignoring a short
remainder as suppliers only. Each full group has c slots to serve
requests from earlier chunks. In chunk order fill as many slots as
possible from waiting requests, then enqueue every W member of this
chunk. Leave final waiting requests unserved.

With all slots available the queue length after a chunk would be
the larger of its old length and the number of W members there.
Losing fewer than c slots per chunk increases the final bound by
at most Kc. Thus drop at most

    Σ_blocks (ceil(s/K) + Kc) ≤ u/64 + O_d(Dg)

targets for an unserved request. From each full group independently
pick one uniform donor y to represent **all** its slots. A donor
can serve at most dc requests globally. For every served request
(x,y) we have w(x) < t(y) by the chunk markers.

**One extra test per target.** All selected donors must stay at
their proxy times when we raise a set of targets to actual times.
For each candidate target x, find the minimum t(y) among selected
donors y with x ≤_R y, including equality. Use infinity if empty.
Drop x if w(x) exceeds this minimum. Propose all remaining targets.

## Why adaptive choice of candidates is harmless

For every active y define

    B(y) = #{x in A : x ≤_R y and w(x) > t(y)}.

List the active downset of y by decreasing true price. Every x
counted precedes the first sampled entry. Hence E B(y) ≤ D,
even without the chunk markers. This holds for each fixed y
before computing W. The members of W can be very biased.

After seeing W and the groups, the expected extra drops over
the donor choices are bounded by

    Σ_groups (1/c) Σ_{y in group} B(y) ≤ (d/c) Σ_{y in A} B(y).

Averaging gives at most u/64. This is why the candidates are
grouped **before** the uniform choice. No independence of W and
the sample is used. Together with unserved requests this proves 1.

## Why the proposals can be reused

Fix any extension w of the updated transcript, using the same
random bits. Exact comparison subroutines reproduce the chunks,
suppliers, W, assignments and test results. True price ranks and
the relative order of some markers can vary. Use their values in
this extension throughout the proof.

Raise all proposed targets X to their true times, propagating along R:

    s(z) = max(t(z), max {w(x) : x in X, x ≤_R z}).

This gives t ≤ s ≤ w, equality to w on X, and equality to t on
**all selected donors** by the extra tests. With the same tie order
it extends R. Every donor still wins since its predecessors can
only disappear. Every proposed target losing in w still loses
since all its true predecessors still precede it. It is earlier
than its donors. This is the [simultaneous transfer](PACKET_SPLICE.md)
with explicit checks in place of a colouring.

Use optimal forward cutoffs for this one extension s. A mistaken
target either passes every cutoff, itself an error, or fails one.
In the latter case its later donor there fails too, a winner
misclassified by the cutoff test. Each losing error pays once and
each winning error at most dc times. Thus there are at most dc e
mistaken proposals, proving 2. In particular with e = 0 the pass
gives actual certificates using just the forward hypothesis.

## Increase the sampling rate as the active set shrinks

Take T = ceil(log₂(H a²)), D₀ = 2^T and Dᵢ = D₀/2^i. Run T rounds
indexed from zero, each consisting of one pass in each orientation
with D = Dᵢ on the same active set. Use the updated transcript in
the second pass. Retire all proposals, breaking ties in favour of
yes. Keep all labels in the matroid. The cumulative number of
wrong marks for any later extension is O_d(D₀e), by summing 2.
Each conflict is an error in at least one pass on the true order.

The ranks of the two proxies sum to n. Inactive labels can consume
at most their number plus O_d(D₀e) of these places, since each
proxy respects all earlier rounds. By 1 the expected active sizes
therefore satisfy

    Uᵢ₊₁ ≤ Uᵢ/4 + O_d(Dᵢg + D₀e).

Writing Vᵢ = 2^i Uᵢ gives 2Vᵢ₊₁ ≤ Vᵢ + O_d(D₀g + 2^i D₀e).
Summing, including the final term, yields

    Σ_{i=0}^T Vᵢ = O_d(n + T D₀g + D₀²e).

Fill in the remaining labels arbitrarily. With expected Hamming
error at most U_T + O_d(D₀e), [sparse repair](../repair/ROOT_REPAIR.md)
costs expected O_d(n + V_T + D₀²e).

## Comparison bill

The chunks cost O_d(u) comparisons. On m distinct marker keys,
including bottom, find n downset maxima and at most u minima by
[batched extrema](../batches/BATCH_BASES.md). One comparison per
target completes the tests. For W compute rank increments on unions
of timestamp classes by [combined passes](../repair/HYBRID_PASSES.md)
with zero forecasts. Recover the exact basis from counts by
minimising total tie ID among matching bases, as in
[unsorted anchors](PACKET_ANCHORS.md). The marker comparison costs
at most one price comparison, since offsets are public. The joint
cost beyond linear active work is in expectation

    O(m H log₂(2H+n/m) log₂(2+n/m)) = O(m D₀ + n/(T+1)).

Indeed for n/m ≤ (2H)^4 both logs are O(a), and above this threshold
the last term suffices. The expected m is O_d(1 + g + Uᵢ/Dᵢ).
Summing over the passes costs O_d(n + T D₀g + Σ Vᵢ), absorbing
T D₀ = O(n). Together with repair this proves the theorem.

## Checks

[BlockReplay.lean](../../LinearMatroid/BlockReplay.lean) proves the
minimum test, simultaneous preservation, cutoff implication, queue
identity bound and scaled recurrence summation. The probability and
complete algorithm are written proofs. [Small checks](../../scripts/check_block_replay.py)
enumerate all sample and donor choices on 70 small binary instances
with overlapping blocks. They check the conditional interference
bill and the mark bound on compatible orders, using smaller groups
and chunks to exercise conflicts.
