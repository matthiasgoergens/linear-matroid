# Reusing imperfect decisions on the original matroid

[Shared donors](BLOCK_REPLAY.md) give exact optimisation with different overlapping cutoff families for winners and losers under arbitrary prior comparisons.

[Stratified replay](STRATA_REPLAY.md) removes the colouring assumption for exact optimisation from one imperfect packet preparation under arbitrary prior comparisons.

A packet is a public set of labels in which we expect the greedy
winners to be a cheap prefix. For example a class of clones always
has this property. What if the exceptions vary with the weight order?

The [splice predictor](PACKET_SPLICE.md) makes a few mistakes and
leaves a constant fraction of the labels unresolved. Running it on
the minor obtained by trusting its guesses can destroy the hypothesis.
Instead keep **every label in the matroid** and refine the predictions
only on the unresolved labels. Earlier guesses work even on the
new artificial orders. This gives an additive error guarantee.

## A single preparation suffices

Take a matroid on n ≥ 1 labels, a partial order R of known comparisons
and a partition into p nonempty packets. Use strict cheap-first prices.
Let e be the maximum, over linear extensions of R, of the minimum
number of winner bits to flip to obtain a prefix in each packet.
Colour whole packets with h colours so that distinct packets of the
same colour have no comparisons across them in the transitive closure
of R. Only the initial order matters. If R is empty use h = 1.

Write H = 1 + log* n and a = ceil(log₂(2H)). **Exact optimisation**
on each input takes expected additional comparisons

    O(n + (p + h e) H a³).

The algorithm does not need h, e or predictions on sampled minors.
In particular p + h e = O(n/(H a³)) suffices for linear comparisons.
For exact packets e = 0 there is no restriction on R. The proof also
allows the smaller charge obtained by summing separate worst errors
for the individual colour classes, since witnesses below use one
colour at a time. One may refine packets before applying the result,
for example by splitting across the levels of a bounded-height order.

This handles the [fixed forecast obstruction](../repair/CLONE_FORECAST.md)
on **all** orders by using its clone classes, without learning their
relative prices or presuming that blocks arrive consecutively.
Nested matroids already have a direct linear algorithm. Here the
interactions between packets can come from any matroid.

## Round on unresolved labels

Maintain a transcript P, initially R, including the transitive
consequences of all comparisons so far. Labels are either marked
yes, marked no or active. Initially all are active. Marks are
predictions. Never contract or delete anything.

On the active subsequence of each packet form up to eight consecutive
chunks of size ceil(s/8) for active size s, shortening the last one.
Find their maxima by linear selection and scanning. Use bottom time
for **every inactive label** and each first chunk. Give every other
active label release time immediately after the maximum of the preceding
chunk. As in [packet shifting](PACKET_SHIFT.md), use positive even
prices and add one for this gap. Propagate to a clock t by taking
the largest release in each label's closed P-downset. Use P from
the start of this pass. The order by clock, breaking ties by a
public extension of P, extends P and t never exceeds actual time.

Compute greedy W on the whole ground set in this order. For each
noninitial chunk with j members in W, mark j distinct active labels
in the previous chunk as proposed winners. Pair these targets with
their distinct donors in W. Every pair (x,y) satisfies w(x) < t(y).
For u active labels, with F the sum of the first chunk sizes, we get

    proposed winners ≥ |W ∩ active| − F,     F ≤ u/8 + p.

Update P with all comparisons. Repeat from the same active set on
the dual with reversed prices and reversed updated P, proposing
losers. Keep the union, resolving any conflict in favour of yes.
The new marks become inactive. Update P again.

## Every later order inherits the budget

For **every** order consistent with the transcript after a pass, at
most 2he of its proposals are incorrect. Fix such an order w. The
comparison transcript reproduces the chunks, the supplier of each
time and the proxy basis W on w, even if the relative order of some
suppliers remains unknown. Use the same random bits. The exact
comparison subroutines can be taken correct simultaneously on all
orders outside a null event, since there are finitely many orders.

Group transfers by packet colour and parity of donor chunk. For
one group raise the targets to their actual times and propagate
these increases along **R alone**. The resulting times lie between
t and w. No donor changes time. Indeed another packet of the same
colour has no R relation to it. In its own packet any target in
its R-downset must be in an earlier chunk by parity and actual
order, and its price is below the donor's release.

This is the [simultaneous splice](PACKET_SPLICE.md#the-simultaneous-witness).
Each target that lost in w still loses because its predecessors
are retained. Each donor still wins because its predecessors can
only disappear. Each such pair is a loser before a winner in one
extension of R, and the endpoints are disjoint within the group.
At most e errors are possible. The dual has the same e by reversing
and complementing. The witness need not respect later comparisons.

Put b = 4he. After i rounds at most ib existing marks are wrong
on **any** extension of the current transcript. This follows by
addition, since the allowed orders only shrink. In particular it
holds for each proxy order in the next round. The two new proposal
sets intersect in at most b labels by applying their error bounds
to the actual order.

## Paying for repeated decisions

If there are Y old yes marks and N old no marks, the primal proxy
uses at most Y+ib inactive winners and the dual at most N+ib
inactive dual winners. Their ranks sum to n. Hence

    uᵢ₊₁ ≤ 2F + 2ib + b ≤ uᵢ/4 + 2p + (2i+1)b.

Run T = ceil(log₂(H a²)) + 1 rounds, or stop if no active label
remains. Then u_T = O(n/2^T + p + Tb) and the sum of active sizes
is O(n + Tp + T²b). Assign remaining labels arbitrarily. The
Hamming error is at most u_T + Tb. Apply [sparse repair](../repair/ROOT_REPAIR.md)
with one occurrence per key, costing expected O(n + H a² (u_T + Tb)).

Why is it affordable to keep all n labels in every pass?

* Only O(uᵢ) comparisons are needed for the active chunks.
* There are O(p) distinct release keys. The n downset maxima
  are [rank-one requests](../batches/BATCH_BASES.md) on these keys,
  costing expected O(p log₂(2+n/p)).
* For each distinct timestamp take its whole class of labels.
  Recover the greedy increments of rank on unions of these classes
  by [combined passes](../repair/HYBRID_PASSES.md), using zero
  forecasts with total count error at most n. The cost is expected
  O(p H log₂(2H+n/p) log₂(2+n/p)). Both displayed p bounds allow
  fewer keys by padding with irrelevant keys. The bottom timestamp
  is public. These counts specify W uniquely by minimising the
  secondary ID sum among matching bases, as in [unsorted
  anchors](PACKET_ANCHORS.md#how-to-avoid-sorting-the-sampled-keys).

Multiplying the last two costs by T = O(a) gives O(n + p H a³).
Indeed for x = n/p ≤ (2H)^4 both logarithms are O(a). Above
that threshold H a log₂²(2+x) = O(x). Together with the live
volume and sparse repair this proves the bound.

## Checks and open point

[PacketReplay.lean](../../LinearMatroid/PacketReplay.lean) checks
the two-order accounting, inheritance of error on nested families
of orders and the geometric recurrence. [PacketSplice.lean](../../LinearMatroid/PacketSplice.lean)
checks the simultaneous transfer implication. The whole algorithm,
colouring argument and cost estimates are written proofs.

[Small checks](../../scripts/check_packet_replay.py) use 80 binary
instances on seven labels with R empty. They enumerate all orders
for the initial error and check all orders surviving each transcript.
The simulation uses three chunks and fully orders sources within
each pass in place of the comparison-efficient subroutines.

The remaining issue is how to find suitable packets. Singletons
give zero error but no saving. The theorem needs only one initial
preparation. Requiring new packets after each guessed contraction
would be a stronger condition.
