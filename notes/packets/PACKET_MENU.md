# Sampling hidden predecessor sets with mistakes

The [true-input window](../boundaries/TRUE_WINDOW.md) uses many **known**
predecessors in a critical price interval. Here the sets can be
hidden, the proposed comparisons can be wrong, and the sets need
not respect any common partial order. There is also a direct
[application to repeated exchange prices](#repeated-exchange-prices).

Use strict cheap-first weights and free structural computation.
Put H = 1 + log* n and B = ⌈H log₂²(2H)⌉. Choose an integer scale
B ≤ s ≤ n, sorting the finitely many sizes with B > n. All constants below may depend on fixed C, η > 0 and ε > 0.

## A comparison primitive

Each target y has up to 2^(Cs) public sets of other labels, called
packets. Sizes and overlaps are unrestricted. There are at most
2^(Cn) public records. A record specifies one **union of packets**
U_y per target. This can encode correlations across rows. A row
may have far more possible unions than packets.

In expected O(n) comparisons assign each y a certified lower key
b(y) from a common sample of O(n/s) labels or a bottom sentinel.
For any fixed record, except on an expected εn rows, the following
holds simultaneously for every threshold t on that row.

    If U_y contains at most Cs labels dearer than y
    and at least ηs labels strictly between t and y,
    then b(y) > t.

The record may be chosen knowing the entire input, before sampling.
The guarantee is per record. We do not take the expected maximum
over records after sampling. There is no need to supply a correct
record or to recognise a failed row.

### Why exponentially many packets are affordable

Take m = min(n,⌈Kn/s⌉) distinct uniform labels, for a large constant K.

1. Intersect every packet with the sample. Keep its d+1 largest
   members, or all if shorter, for a fixed constant d chosen below.
   Use d+1 rounds of [batched set maxima](../../THEORY.md#verification-and-sampling).
   Sort the combined representatives **within each row** by learning
   every pair there, again as two-element extrema requests. Even
   n(d+1)² 2^(2Cs) requests on m keys cost only
   O(m log₂(2 + n(d+1)² 2^(2Cs)/m)) = O(n) expected comparisons.
   In particular the targets are not part of this bill unless sampled.
2. Expand every record by all vectors of n integers from 0 through d.
   In row y guess that j sampled members of U_y are dearer than y.
   Forecast the (j+1)st largest sampled member of U_y, or blank if
   absent. The sorted representatives suffice. Anything omitted from
   a chosen packet has d+1 larger members in that same packet. Take
   unions by label, removing duplicates.
3. Apply the [sorted row lemma](../prices/CHAIN_PROBE.md#the-row-lemma) to these
   forecasts, spending O(n) comparisons to leave at most εn/3
   forecasts unresolved **in each expanded record**. The logarithm of
   the expanded menu is at most (C + log₂(d+1))n. Use the highest
   representative certified cheaper than y as b(y), default bottom.

For a fixed record, in a row satisfying the noise bound, the expected
sampled blocker count is at most C(K+1) for s ≤ n and m capped at n.
Choose d large enough that exceeding it costs at most ε/3 probability
by Markov. When there are at least ηs cheap members, the sample misses
the highest ⌈ηs⌉ of them with probability at most exp(−Kη), or zero
for the full sample. Choose K first to make this at most ε/3.
If neither failure occurs the expansion using the actual counts
(clipped elsewhere) forecasts the highest sampled cheap member here.
The simultaneous row lemma permits this choice **after** sampling.
A resolved forecast proves the required lower bound for all t at once.

## A sufficient condition for arbitrary matroids

Let P be any previously learned comparison order, possibly empty.
Replace b(y) by the largest b(z) on the weak P-predecessors of y.
This is one more set maxima batch on sampled keys. Break ties by a
public extension of P. Solve the resulting proxy basis exactly using
the [repeated-key bound](../adaptive-tests/BLOCK_PILOT.md#4-exact-solution-with-polynomially-many-copies-in-h)
as in [packet thresholds](PACKET_THRESHOLD.md#pack-a-downset-under-a-single-key).
There are O(n/B) keys after splitting equal keys in public tie order
into chunks of size B. Handle the sentinel separately. This costs
expected O(n) comparisons.

At the true basis G draw the exchanges x → y with x a winner and
y a loser. Remove all edges already known in P. Choose one record
for analysis and remove every edge for which the primitive's two
premises hold with t the weight of x. Write ν for the maximum matching
size left. The proxy basis F satisfies

    E |F − G| ≤ ν + εn.

Indeed every proxy key is at most its true weight. The propagated
keys respect P. On a successful row the new key of y exceeds the
true weight of each covered x. Thus every reversed exchange is
residual or touches a failed row. The [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
charges distinct failures. The best record can be used, since it
is fixed before sampling. In particular a preparation costing expected
O(n) on every minor with E ν ≤ n/200 would suffice for the general
conjecture by [repair](../repair/PREDICT.md), taking ε = 1/500.

This condition still needs a construction of packets and records.
Choosing all labels as singleton packets at s = B is generally too
expensive, and describing an arbitrary useful label per row can
require more than linear advice.

## Repeated exchange prices

Give each y a public neighbourhood N_y of at most 2^(Cs) labels.
For a nonloop loser y let x(y) be its most expensive winner exchange
partner. The groups of equal x(y) can be completely hidden.

**Local guarantee.** Let h count the nonloop losers y with fewer
than ⌈ηs⌉ cheaper members of their own group in N_y. We can predict
a basis with at most h + εn expected misses in linear comparisons.
No assumptions on exchanges between neighbourhoods are needed.

Use singleton packets on each N_y. A record specifies a basis G
and a vector counting how often each winner is named as x(y).
There are at most 2^n choices of G and at most 2^(2n) count vectors
by stars and bars. For fixed G the vector uniquely identifies the
assignment whenever realisable. Any alternative choosing from the
same supports and changing at least one maximum strictly decreases
the sum of chosen true positions, contradicting equal counts.
Enumerate the realisable records by unweighted search.

After sorting representatives we can forecast the **cheapest**
sampled member of y's own group inside N_y. This variant needs no
blocker counts. If at least ⌈ηs⌉ group members there are cheaper
than y, the probability of missing all of them is at most exp(−Kη).
Every member of the group is dearer than x(y), so a successful probe
protects the entire fundamental support. Loops never win. Apply
the same row lemma with accuracy ε/2 and exp(−Kη) ≤ ε/2.

For example, partition into public blocks of size at most 2^(Cs)
and use all blockmates as neighbours. If g counts distinct pairs
(block, latest exchange partner) across the actual losing labels,
then h ≤ ⌈ηs⌉g. Consequently **g = O(n/B) at scale B on every
minor** suffices for exact expected linear comparisons, by choosing
η sufficiently small and handling bounded B by the general solver.
The relevant price can be outside the block. Distinct fundamental
circuits can have the same latest partner. Reversing and dualising
gives the corresponding earliest losing partners of winners.

## Verification

[PacketMenu.lean](../../LinearMatroid/PacketMenu.lean) checks containment
of the union's top entries, retention of the highest cheap witness,
propagation of certified keys, and the uncovered support edge for
a proxy gain. [ChainProbe.lean](../../LinearMatroid/ChainProbe.lean) handles
the sorted row budget. The sampling, menu construction, matching
application and overall complexity are written proofs.
