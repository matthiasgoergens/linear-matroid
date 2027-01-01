# Witnessing several packet errors in the same order

[Stratified replay](STRATA_REPLAY.md) removes the colouring assumption for exact optimisation from one imperfect packet preparation under arbitrary prior comparisons.

[Replaying imperfect packet decisions](PACKET_REPLAY.md) gives exact optimisation from one preparation, charging additive error while keeping every retired label in the matroid.

[Sampling packet anchors](PACKET_ANCHORS.md) removes the colour
condition for prediction and replaces sorting the proxy keys by
a submodular count query, also improving the expected exact bound.

Take an arbitrary matroid M, a known partial order R of comparisons,
and a partition of its n labels into p packets. We minimise in the
unknown strict order, using a public tie break. For any linear
extension, measure the Hamming distance of its greedy winner bits
from the nearest choice of a cheap prefix per packet. Let e be the
**maximum** distance over extensions. The exceptional labels and the
prefix lengths may change completely from order to order.

**Prediction theorem.** For an integer b ≥ 2, use

    O(n log b + bp log(2+bp))

deterministic comparisons to predict a set of rank(M) labels missing
at most

    n/b + p + c e

true winners. Here c is the number of colours of an explicit graph
on at most n transfers, constructed without more comparisons. If R
has no comparisons across packets then c ≤ 2. More generally c ≤ 2h
when the packets can be coloured with h colours so that distinct
packets of one colour have no R comparisons between them. Use the
transitive closure throughout. Neither e nor a colouring is needed
to run the predictor.

For example, with bounded c, p = O(n/log n), and sufficiently small
constant e/n, this meets the [prediction target](../repair/PREDICT.md) for
large n by taking b a sufficiently large constant. A general linear
algorithm would need such a preparation, or equivalent progress,
at each recursive call. We have no universal construction.

The [exact packet shift](PACKET_SHIFT.md) assumes e = 0.
[Freezing](PACKET_FREEZE.md) requires a width condition but only
bounds errors in the real order. Here there is no width condition.
The second theorem below uses two endpoint matroids and needs no
colour bound at all.

## Pay for one target per donor

In a packet of size s learn consecutive chunks of size ceil(s/b),
possibly shorter at the end. Learn the sets and their maxima by
balanced multiselection. Sort all chunk maxima together.

For analysis write w for the actual positive even ranks. Give a
first-chunk label release time zero. Otherwise use the previous
chunk maximum plus one. Put t(z) equal to the maximum release in
the closed R-downset of z. Thus t is nondecreasing along R and
t(z) ≤ w(z). Sort by (t, public ID), where IDs follow any fixed
linear extension of R. This proxy order is known from the maxima.
The even ranks themselves are never needed.

Compute proxy greedy by uncharged rank tests. In each noninitial
chunk match its proxy winners y injectively to arbitrary labels x
of the preceding chunk. Call (x,y) a transfer. Mark exactly these
targets x, then pad arbitrarily to the rank. The donors are distinct
and so are the targets. At most F = Σ ceil(s/b) ≤ n/b+p winners
were in first chunks. Every transfer satisfies

    w(x) < t(y).

## The simultaneous witness

Two transfers (x,y) and (a,z) conflict if either

* x equals or precedes z in R, and the maximum of x's chunk is
  at least t(z), or
* a equals or precedes y in R, and the maximum of a's chunk is
  at least t(y).

These are public tests. Within one packet, use the parity of the
donor chunk index. If two transfers have the same parity and a
target precedes the other donor, the target's chunk must be strictly
earlier than that donor's chunk. Its maximum is then below the
donor's release. Equality of the labels is also impossible. This
proves the 2h bound.

Fix one independent set of transfers with target set X. Define

    s(z) = max({t(z)} ∪ {w(x) : x in X, x ≤_R z}),

using reflexive closure. This is a proof construction. Sorting by
(s, public ID) gives one legal order because s is monotone on R.
We have t ≤ s ≤ w. Each target x has s(x) = w(x), so every actual
predecessor still precedes it. Each donor y has s(y) = t(y) by
independence and the transfer inequality. Its predecessor set can
only shrink from the proxy, since all times weakly increased with
the same tie break.

Thus every wrongly marked x still loses, while its donor y still
wins, **in the same extension**, by diminishing returns. Moreover
x precedes y there. The pairs have disjoint endpoints within the
colour. Each forces a distinct error in any choice of packet
prefixes. There are at most e mistaken marks per colour, giving the
claimed bound after padding. It also suffices to use a fractional
cover by independent sets, charging each wrong transfer its total
cover weight.

The uniformity over orders matters. Take three parallel pairs
(a,b), (c,f), (e,d), actual order a,b,c,e,d,f, packets {a,c,e}
and {b,d,f}, no prior comparisons and singleton chunks. The actual
packet bits are perfect prefixes. Yet d is released just after b,
before e is released just after c, so the proxy winner d marks the
actual loser b.

## Transferring between different matroids

Now take [endpoint matroids](../boundaries/GAP_QUERIES.md) Q and L on m labels,
with ranks q and l and gap g = l−q. Assume the actual local winners
lie between their greedy answers. Suppose in every extension of R,
whenever x precedes y in one packet,

    y wins in Q  implies  x wins in L.

This permits a winner of L after a loser of L, and a loser of Q
before a winner of Q. With no prior comparisons the precise obstruction
is a disjoint L-circuit through x and Q-cocircuit through y: put
the circuit ending in x before the cocircuit beginning with y.
Conversely a violating order supplies these witnesses from the two
greedy tests.

Use Q for the proxy scan. The single-transfer version of the witness
above preserves an actual L loss at x and a proxy Q win at y, which
is forbidden. Thus the marked set C consists of certified L winners,
with |C| ≥ q−F. Reverse the order and use the dual endpoints L*, Q*.
The hypothesis is unchanged by contraposition, so this gives
certified Q losers D with |D| ≥ m−l−F. No colouring is required.

These certificates concern the endpoints. They do **not** yet fix
true local memberships. One may use C alone as a prediction inside
L, missing at most g+F members of L. For irrevocable progress:

* Contract C in L. The auxiliary minimum basis consists of the
  remaining L winners.
* Delete D in Q and maximise in the dual of that restriction.
  Its winners are the remaining Q losers.

The two auxiliary grounds may overlap. Their total size W and total
rank K satisfy

    W = 2m−|C|−|D| ≤ m+g+2F,
    K = l−|C| + m−q−|D| ≤ 2g+2F.

Half-sample both problems, recursively solve the samples, then use
the [Karger filter](../../THEORY.md#verification-and-sampling). Every
non-survivor in the first ground is a certified L loser, and every
non-survivor in the second is a certified Q winner. Every still
uncertain label belongs to at least one survivor list, except
possibly labels of C ∩ D. Such labels belong to neither ground and
are already known to be in G(L) − G(Q). Put them directly in the
residual. The overlap must be accounted for even when both filters are perfect.

Write i = |C ∩ D| ≤ g. The expected total recursive volume for this
block, including the residual contribution, is at most

    W/2 + 2K + i ≤ (m + 11g + 10F)/2.

Thus a collection of disjoint blocks with a linear total surplus
Σ(m−11g−10F) yields a contracting recursion if the preparation
and shifts together cost linear comparisons. In the special case
g = 0 direct packet certification is preferable.

### A version with both kinds of slack

For prediction alone, allow in each extension a packet-prefix mask
missing or contradicting at most e forced bits in total (Q winners
omitted plus L losers included). Use Q proxy donors. The same
simultaneous witness charges at most ce marks outside the true L
basis. Hence at least q−F−ce marks belong to that basis, so the
marked set misses at most g+F+ce winners of any local answer between
the endpoints. This conclusion uses neither the
locations of errors nor the correct packet cutoffs. The exact
filtering argument above requires the stronger zero-error condition.

## Checks

[PacketSplice.lean](../../LinearMatroid/PacketSplice.lean) verifies the
time construction, preservation of both greedy bits, single-transfer
endpoint implication, and arithmetic for prediction and W+4K.
The colouring, matching and sampling composition are written arguments.
Run `python3 -B scripts/check_packet_splice.py` for exhaustive extensions of
small random binary instances. The checker uses sorting to expose the
chunks and compares against true winners. It is not a cost benchmark.
