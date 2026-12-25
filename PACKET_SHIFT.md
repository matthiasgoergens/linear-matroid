# Advance packets and repair the order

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
This complements [chain pivots](CHAIN_PIVOTS.md), which use a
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

[Lean](LinearMatroid/PacketShift.lean) checks the time inequality
(using the strict gap convention), the mixed order construction and
transfer for arbitrary prefix-dependent decision functions, the
sum charge and the halving arithmetic. The recursive comparison
account and the matroid applications are written proofs.

The missing step for arbitrary matroids is to obtain sufficiently
few packets cheaply, or to handle the small packets some other way.
A singleton partition gives only the sorting bound. This argument
also applies separately inside known independent
[exchange components](SWAP_COMPONENTS.md), using local packet counts.
