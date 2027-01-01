# Test all extreme rules without sorting the anchors

[Sampling only the targets](../sampling/PACKET_SURPLUS.md) charges the unresolved count to joint target error and reduces the recursive cost by setting aside the largest packets.

[Paired delays](PAIRED_DELAY.md) pay for unresolved keys by disagreement on one shared sample and improve the exponent for imperfect one-sided cutoffs.

[Downset replay](DOWNSET_REPLAY.md) removes the reverse cutoff family by recursing on fewer keys while keeping the original matroid and order promise.

[Trimming sampled packets](TRIM_PACKET.md) removes the block size
bound when few comparisons are known within each hidden block.
The false predictions are charged to a single contraction per side.

[Refreshing the screen](../batches/REFRESH_SCREEN.md) gives n L^(1/2+o(1))
expected comparisons under inverse logarithmic switch decay at
one scale. Only the original pointers need to survive into minors.

[Screening intervals](../batches/INTERVAL_SCREEN.md) handles hidden wide brackets
and gives o(n L) expected comparisons when normalised switch counts
vanish at the single scale 2^L, with L the general comparison factor.

[Short paths in improving exchanges](../batches/BANDWIDTH.md) give an exact
log-star rate in the hidden bandwidth of the improving graph.
The same note reduces two pointers to one with hidden exceptions.

Fix a comparison transcript P on n labels of an arbitrary matroid.
Minimise in a strict order extending P. All structural work is free.
Let H = 1 + log* n, L = ceil(H log₂²(2H)).

**Unsorted sample theorem.** Sample the labels independently with
probability p = 1/d, for an integer d ≥ L. In expected O(n)
comparisons, for **every** outsider x decide exactly whether some
[extreme rule](../prices/SWING_INSERT.md#two-tests-against-a-sorted-list)
naming x using only sampled partners succeeds. On success give the
correct global decision. On failure give both tightest thresholds
when they exist, except on a named set of expected size at most
2n/d. The exceptional allowance concerns threshold identities only.
The algorithm does not need the sample order.

**Local consequence.** Partition any hidden G into sets W each
within a true interval of at most t ground labels. For all but

    pn + 2n/d + d Σ_W σ(W)                                  (1)

members of G in expectation, we either settle membership or give at
most two anchors, one within t positions of the label in the actual
order. Here σ is the [maximum simultaneous switch](../lower-bounds/SWING.md) inside W
in the original instance. The pn term counts sampled members as exceptions.
We do not know which pointer is close. Every reported
pointer has its direction certified.

In particular with G the whole input and Σ σ(W) ≤ A n/log₂ t,
take d ≥ max(L, 6/ε) and log₂ t ≥ 2Ad/ε. Then at most εn labels
in expectation lack the guarantee. For fixed A and ε we may take
t = 2^O(L), rounding to suitable dyadic sizes. If t exceeds n,
sort directly for the finitely many small sizes. This reaches the
inverse logarithm for **localisation**. The [exact sorted-chain
reduction](../prices/SWING_BANDS.md) has a stronger hypothesis and a stronger
conclusion. The [interval screen](../batches/INTERVAL_SCREEN.md) gives a faster exact
solve at this decay rate. A linear bound here remains open.

## Pack a downset under a single key

Write ↓x for the weak downset in P and Dₓ for the strict downset.
Give key y one occurrence of each element of ↓y, with y last.
Occurrences of the same ground element are parallel copies.
For the sample S find the optimal occurrence basis F on sampled
keys alone. A greedy scan of any prefix of complete sampled packets
spans their entire union. To keep the comparison cost linear, discard
all copies of each
ground label except the one in its cheapest sampled packet, using a
single [set minima batch](../../THEORY.md#verification-and-sampling).
Discarded copies are always skipped and no complete prefix loses
span. There are now at most n occurrences. Split each packet into
consecutive groups of at most L, retaining the public order for ties.
There are at most |S| + n/L groups. Use the [bounded multiplicity
solver](../adaptive-tests/BLOCK_PILOT.md#4-exact-solution-with-polynomially-many-copies-in-h)
with ambient size 2n. Its expected cost conditional on the sample
is O(L |S| + n), linear in expectation. For filtering, keep the
original packet tags on F and use the **full** packet of each outsider.

Insert just the packet of outsider x. Its last occurrence loses iff

    x ∈ cl(Dₓ ∪ ⋃ {↓y : y in S cheaper than x}).               (2)

This is exactly success of a last rule, by [redirection](../lower-bounds/REDIRECT.md).
Indeed the union is the smallest forced prefix after putting all
cheaper sample keys before x. If it fails to span x, putting it
immediately before x witnesses failure of any proposed last rule
using just those keys. Apply the same argument in the reversed dual
with the same sample for first rules.

## One threshold per packet

Here is the general comparison tool. We know a sampled optimum F
but not its order. For each unsampled packet X designate one
occurrence, at any fixed place within it. We want its membership on
restoring just X. For a set A of sampled keys let F_A be their part
of F. Use the [occurrence filter](../batches/OCCURRENCE_FILTER.md#2-how-a-label-uses-the-lemma)
function

    g_X(A) = r(X ∪ (F − F_A)) − |F − F_A|,
    f_X(A) = g_X(A) − g_X(∅).

The function f_X is nonnegative monotone integer submodular. In a
descending scan of the sampled keys delete their parts of F. After
each deletion, imagine inserting X after everything still present.
The designated bit can only go from losing to winning. If f_X does
not jump the entire winning subset of X stays fixed, by monotonicity
of every bit and equality of the total counts. Thus an ordered list
of positive jumps suffices to find the first deletion turning the
bit on. Just simulate the listed deletions, since skipped zero
marginals stay zero after more deletions. For the true query the
deleted keys are those heavier than x. So **one comparison with
the first turning key** answers the question. Constant bits need
no comparison.

For (2) the turning key is precisely the earliest maximum among
all last-rule premises, including impossible ones. Indeed as we
grow a cheap sample prefix from empty, its downsets first span x
over Dₓ at this key. Conversely every premise whose maximum lies
in that prefix is implied by placing the whole prefix before x
unless it is impossible. An impossible last premise contains a
successor of x, whose downset already contains x. A constant loss
uses the empty premise and constant win means no last rule. Reverse
for first rules.

## Truncate and handle the few overflows together

There is one subtlety. Reporting every ordered jump can cost too
much. Take b = d². Compute the ordered positive jumps of min(b,f_X)
for all unsampled packets simultaneously by the [small budget
algorithm](../batches/SPAN_BATCH.md#a-tool-for-small-budgets). Conditional on
m sampled keys this costs expected

    O(m log₂(2 + n b²/m)).

It is zero at m = 0. By concavity and E m = n/d its mean is
O((n/d) log₂(2+d⁵)) = O(n).

A list reaching the cap includes the jump that crosses it. If the
bit turns by then, we know the genuine threshold. If it never turns
and the cap is not reached, the bit is constant. Otherwise compare
the final listed key with x. If it is cheaper, not even the cap
has been reached at the actual deletion prefix and the bit is zero.
This already certifies x in the application. If it is heavier, put
the packet on the overflow list. Only these rows can still need
identities on a failed certificate test.

Let P_x denote the heavier sampled keys and K = Σ f_X(P_x) over
outsiders. The sum of g_X(P_x) over outsiders has expectation at
most nd. In detail, the number of occurrences of packet x
that win in the sample with x present ignores x's own coin. Its
sum weighted by sample inclusion has expectation at most n by
rank, and the outsider sum has expectation at most (1−p)n/p.
Thus E K ≤ nd. There are at most K/b overflows.

For these rows apply [spanning at logarithmic cost](../batches/SPAN_BATCH.md)
on the m columns to recover a subset of P_x of the same f_X value
for each. It gives the exact bits by the same monotonicity argument.
With u = m + number of overflow rows the conditional cost is
O(u log₂(2+K/u)). Joint concavity and E u ≤ 2n/d give expected
O((n/d) log₂(2+d²)) comparisons. This proves the theorem, including
the bound on missing identities after both orientations. One may even
take b = 2^d d² instead. The list bill becomes O((n/d)(d+log₂(2d)))
and the expected identity exceptions over both orientations drop
to at most 2n/(d 2^d).

## Why at least one pointer is close

Inside a fixed W call x uncovered if there is no rule naming x with
partners in the other sampled members of W, regardless of success.
The event ignores x's own coin. All uncovered sampled members form
a switchable set, since otherwise the [extremal rule lemma](../prices/SWING_INSERT.md#two-tests-against-a-sorted-list)
gives a rule among them. Hence the expected number of uncovered
members of W is at most d σ(W). For a covered outsider with neither
test successful, a local premise gives a threshold inside the
interval. Tightening can only move it towards x. This proves (1).
The partition and input must be fixed before sampling.

## Formal scope

[PacketThreshold.lean](../../LinearMatroid/PacketThreshold.lean) proves
monotonicity of the bit, preservation across a zero jump, existence
of a threshold, the one-comparison test and the overflow count.
The random sampling, comparison bounds, application to downsets and
proximity theorem are mathematical proofs.


[Finite checks](../../scripts/check_packet_threshold.py) enumerate all legal orders
to derive the thresholds independently on 40 binary instances and
their reversed duals. They try all samples, four caps, and every
equal-value fallback subset on overflow. They simulate the jump and
basis answers directly, without testing the complexity of those solvers.
