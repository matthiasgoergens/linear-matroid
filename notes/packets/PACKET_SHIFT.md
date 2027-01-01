# Advance packets and repair the order

[Replaying imperfect packet decisions](PACKET_REPLAY.md) gives exact optimisation from one preparation, charging additive error while keeping every retired label in the matroid.

[Random pairing versus fixed batches](../rivals/CLONE_BATCH.md) gives sharp
one-round prediction bounds for p groups of interchangeable labels.
Random comparisons cost Θ(n + p²) in the worst case and a fixed
comparison graph costs Θ(np).

[Sampling packet anchors](PACKET_ANCHORS.md) removes the colour
condition for prediction and replaces sorting the proxy keys by
a submodular count query, also improving the expected exact bound.

[Simultaneous packet witnesses](PACKET_SPLICE.md) allow changing
exceptions and transfers between two different endpoint matroids.

Let P be the known comparison order. Partition the labels into p
packets. In **every** linear extension of P the greedy winners in
each packet must form a prefix of its own order. We allow comparable
members here. For example, a class of clones is a packet even with
no prior comparisons. More generally this can be checked by unweighted
search. Minimise with ties broken by ID.

**Theorem.** With logs clipped below at one, deterministic additional
comparison cost is

    O(n + p log p log log log p).

In particular an average packet size of order log n log log log n
suffices for linear comparisons. Packet sizes may be very unequal.
This complements [chain pivots](../boundaries/CHAIN_PIVOTS.md), which use a
density hypothesis on every antichain. Here we need just one partition.
The count excludes all unweighted computation.

## One round

Divide each packet of size s into at most eight consecutive chunks of
size ceil(s/8), with the last possibly smaller. Learn only the sets
and their maxima by a constant number of linear selections and scans.
Sort the at most 8p maxima across all packets.

Give every label in the first chunk release time zero. For each
later chunk use as release time the key of the **previous** chunk's
maximum plus one. Here keys are twice the positive ranks in the true
order, so this puts the release strictly between consecutive keys.
Only the relative order of the maxima is needed. This advances labels, possibly
violating P. Repair by taking

    time(y) = max { release(z) : z ≤_P y },

including y itself. Order by time, breaking ties by any fixed
topological order. This proxy order extends P. Compute its greedy
basis for free. Whenever a chunk other than the first has at least
one proxy winner, mark **all** of the preceding chunk.

### Splice two orders to prove safety

For any true key w(a), time(a) ≤ w(a), since each predecessor was
released no later than its own key. For a proxy winner y and an x
in the preceding chunk we have w(x) < release(y). Therefore the
**entire true prefix through x** precedes y in the proxy order.
Indeed time(a) ≤ w(a) ≤ w(x) < release(y) ≤ time(y) for every a
in this prefix, irrespective of how ties were broken.

Take the true order through x and append the proxy order with that
prefix removed. The result extends P, since the removed prefix is an
ideal. The predecessor **set** at y has not changed from the proxy
order, so y wins. Hence x wins by the packet hypothesis. Its prefix
is the true one, proving the mark. This argument does not assume
clones, or even that different packets interact weakly.

### Progress

The first chunks contain at most F = n/8 + p labels altogether.
Every other chunk with j proxy winners pays for at least j distinct
marks in the previous chunk. Thus at least r−F winners are certified
where r is rank. Apply the same pass in the dual with reversed order
to certify at least n−r−F losers. The reversed packets have the
prefix property by complementation. At most n/4 + 2p labels remain,
at most half when n ≥ 8p.

Add all actual comparisons used to P, including the selection
transcripts. The certificates hold for every remaining extension.
Contract the marks and delete the certified losers. Every extension
of the induced order on the survivors lifts to an extension of the
full order (add the specified chain and topologically sort). The
greedy answer on survivors is unchanged by these fixings, by lifting
competing bases of the minor. Thus the packet property persists.
One round costs O(n + p log p).

Already, stopping at 8p and sorting gives O(n + p log p log log p).
Indeed rounds above p log p cost linear in their current size and
below it there are O(log log p) rounds. The next argument saves
one more logarithm.

## How much of the representative order do we need?

There is a cheaper option when representatives of each packet are
spread out. Use at most m chunks per packet, of length hᵢ = ceil(sᵢ/m)
except possibly the last. Partition the chunk maxima into b consecutive
buckets by multiselection. We need only the sets, ordered by bucket,
and the least key of each bucket. Using balanced splits by count this
costs O(n log(2m) + pm log(2b)) including the chunk selections.

For packet i let Cᵢ be the largest number of its representatives in
any one bucket. Use the same proxy, replacing a positive release by
the **least key in the bucket** of the preceding maximum. This only
advances releases, so the time inequality still holds. Number chunks
from one. A proxy winner in chunk j > Cᵢ+1 certifies every member
of chunk j−(Cᵢ+1). Indeed its maximum is in a strictly earlier bucket
than maximum j−1. Otherwise all Cᵢ+1 consecutive maxima from
j−(Cᵢ+1) to j−1 would be together. The strict gap needed by the
splice follows even when releases tie.

Charge the proxy winners to the indicated distinct earlier chunks
as before. This leaves at most

    F = ∑ᵢ min(sᵢ, (1+Cᵢ) hᵢ)

unpaid. After both orientations the number left is at most F + F*.
The two partitions of representatives need not coincide. Every mark
is safe regardless of whether the measured budget is good.

For example take m = 32. If packets of size at least 32 with Cᵢ ≤ 2
carry at least 15/16 of the mass in each orientation, each fee is
at most (15/16)(3/16)n + n/16 < n/4. If a constant b suffices
throughout, this gives deterministic linear comparisons even for
packets of constant size. No uniform spread assumption is implicit.
Packets in disjoint weight intervals can have severe collisions.

**Adaptive version.** For fixed m, refine balanced buckets from the
top until the sum of the fees is at most n/2 or singleton buckets
are reached. Count each refinement level once. If the coarse test
fails, use the exact previous-maximum release on the sorted maxima,
as in the original round. For m = 32 and n ≥ 8p this also halves
the input, counting only current nonempty packets. If the coarse
test fails and n < 8p, sort the current labels and finish. With dⱼ refinement levels in round j the cost is

    O(∑ⱼ (nⱼ + pⱼ dⱼ)).

Use the sorted-packet finish below at the same stopping size to keep
the original worst-case guarantee. Alternatively keep attempting
the coarse test regardless of the number of current packets. One can interleave both
algorithms and take the first answer at a factor of two. Thus the
constant-size example above need never pay for the sorted finish
when the spread condition continues to hold. If it holds only
until a small tail remains, the cost of that tail must be added.

## Sorted packets cost O(n + p log p)

Suppose each packet is internally sorted. At a recursive call choose
a weighted median of packet medians with packet lengths as weights,
in linear work in the number of active packets. Split at this key
into an initial segment A (including the pivot) and its complement B.
For a singleton solve directly. Each side has size at most 3n/4 + 1,
so use a constant-size sorting base. Find the split in each list by
scanning from both ends alternately. This costs O(1 + min(a,b))
for a list with a and b members on the respective sides.

Record the split. Greedy on A uses restriction, and greedy on B
contracts all of A. Every pair of legal side orders can be
concatenated. Thus for each packet either **all its A labels always
win**, or **all its B labels always lose**. Otherwise concatenate
an A order witnessing a loss and a B order witnessing a win. Decide
which guarantee applies by unweighted search, retire the corresponding
part and recurse on the two minors with the fixings made. Each packet
goes to at most one child. The min(a,b) charges pay for retired
labels, and the constant charges sum to O(p log n) across all levels.
This is O(n + p log p) since p log(n/p) = O(n).

## Combining the bounds

Put L = max(8,ceil(log p / log log p)), using base two clipped logs.
Stop the rounds at n ≤ pL, using the original p throughout. Above
p log p the costs still sum geometrically. Between p log p and pL
there are O(1 + log log log p) rounds. Split remaining packets
arbitrarily into lists of length at most L. There are at most 2p
lists and sorting inside them costs O(pL log L) = O(p log p).
Use the sorted algorithm. This proves the stated bound.

## Scope

[Lean](../../LinearMatroid/PacketShift.lean) checks the time inequality
(using the strict gap convention), the mixed order construction and
transfer for arbitrary prefix-dependent decision functions, the
sum charge, bucket separation and the halving arithmetic. The recursive comparison
account and the matroid applications are written proofs.

The missing step for arbitrary matroids is to obtain sufficiently
few packets cheaply, or to handle the small packets some other way.
A singleton partition gives only the sorting bound. This argument
also applies separately inside known independent
[exchange components](../exchanges/SWAP_COMPONENTS.md), using local packet counts.
