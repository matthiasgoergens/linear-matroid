# Why a fixed packet hierarchy must sometimes reopen its packets

There are matroids given as two disjoint bases where **every**
weight-independent regular hierarchy from [packet crossing](PACKET_CROSSING.md)
can give a very poor proxy. Randomising the hierarchy does not fix
this. Even a decoder with the complete local orders and unrestricted
adaptive comparisons of the surviving representatives can have
expected membership error at least

    (1/4 − o(1)) n

on some input. This exceeds the [ticket repair](../repair/TICKET_REPLAY.md)
sufficient threshold of 0.174 n. It rules out a particular prediction
guarantee. It does not rule out more powerful repair or a general
linear comparison algorithm.

## A smaller translation switch

Use the [hidden translation idea](../adaptive-tests/SHIFT_PAIRS.md),
now over the field of three elements. Put r = 2^k and index two
banks of r coordinates by binary k-vectors. Use the 2r unit vectors
L_i,R_i as targets. For each s include two selectors

    (u_s, u_s), (u_s, −u_s),       u_s(i) = (−1)^(s·i),

where the exponent uses binary dot product. The character vectors
are orthogonal with squared length r, nonzero modulo three. Pair
terms differing in a coordinate where two frequencies differ to see
the cancellation. Since 2 is invertible the selectors are another
basis. This gives n = 4r labels.

Choose a uniform binary shift d. Put the r selectors with sign
(−1)^(s·d) first. Then put the pairs L_i,R_{i+d} in public i order
with independent fair orientations, then the unused selectors.
Use public tie orders inside each selector group. The first r
columns span the graph of the translation T_d because u_s is its
eigenvector with the indicated sign. In the quotient the map
(x,y) ↦ y−T_d x sends each pair to opposite unit vectors. Greedy
takes exactly the first member of each pair in addition to all the
early selectors.

The shift can be learnt with k comparisons against a fixed target
using the positive selectors at the k unit frequencies. One more
comparison per pair solves this whole distribution. The example
isolates the cost of fixing the comparison layout too early.

## Free local orders, adaptive exports

Take b independent copies concatenated in public order. Write
m = br = n/4. Before seeing the order choose a graph of q comparison
pairs, possibly at random. Give away all its answers, and even reveal
the shifts after the graph is chosen. Then allow arbitrary adaptive
comparison access involving exported labels. For definiteness let t
count the number of distinct labels exported, and require both ends
of every additional query to be exported. Labels may be exported
during the computation. The decoder returns any membership mask.

With L its Hamming error,

    E L ≥ m − E q/r − E t/2.                                    (1)

Every possible target edge belongs to only one shift within its copy,
so the graph hits at most E q/r true pairs on average. Additional
queries hit at most t/2 more since pairs are disjoint. Flipping
an unqueried pair changes no comparison along the adaptive path,
and changes both correct answer bits. Averaging the two orientations
costs one error even for a decoder outputting both or neither.
With only one exported end required replace t/2 by t.

This also gives a binary variant. Contract the mates in the
[original switch](../adaptive-tests/SHIFT_PAIRS.md#a-hidden-translation)
and delete nothing else. The early graph-of-translation argument
is unchanged. There are 2r pairs per 10r labels, r a power of three.
Thus the leading fraction is 1/5, with the same two deductions.
Keeping the original two-base binary construction gives 1/6.

## Applying the bound at one height

At any fixed height h of the regular hierarchy let s_h denote block
size. Give away all internal block comparisons. There are at most
n(s_h−1)/2. Above h, every key used to define the conceptual proxy
is a representative already present at h, including the keys that
determine orders inside later packets. Below h, all constituent
orders are available for free. Hence the proxy and its exact
greedy basis can be reconstructed in the model of (1), regardless
of how the actual implementation computes the shuffle counts.

For the caps of [packet slices](PACKET_SLICES.md), the number of
representatives here is at most 9n 2^(−(1−β)h). For each fixed h
the hypothesis bounding log* s_h by a fixed polynomial bounds s_h
by an absolute constant, however enormous. The root height therefore
tends to infinity. Use one copy, let r grow, then let h grow. This
proves the claimed lower bound. The same reasoning works for the
caps of [run packets](RUN_PACKETS.md) at fixed positive ε on a full
input. A bounded number of independent or jointly random preselected
hierarchies does not help. Take the union of the local graphs and
allow comparisons between all their exports.

In particular on these inputs a fixed scheme meeting error δn for
δ < 1/4 with o(n²) local pairs must expose at least
(1/2 − 2δ − o(1))n labels on average to comparisons beyond its
local graph. At δ = 0.174 this is 15.2% of all labels. These
statements concern the information used for prediction. Intermediate
comparisons outside this model could themselves be useful.

## How much adaptation before fixing the layout?

Allow a preliminary message A depending on the entire input and
private coins W. Write I for its conditional mutual information
with the input given W, in bits. Even with such advice, for the
ternary construction,

    E L ≥ m − E q/r − m √(I ln 2/(2b)) − E t/2 − √(2m I ln 2).   (2)

Indeed condition on W,A to fix the graph. In each copy the fraction
of pairs it hits is a function of that shift in [0,1]. Replacing
its posterior by uniform changes the mean by at most the total
variation distance. By Pinsker and Cauchy–Schwarz the sum of these
changes is at most √(b I ln 2/2), since the shifts were independent
and their individual information gains sum to at most I.

For the orientation loss compare the true joint law with the law
keeping W,A and the shifts jointly unchanged but resampling all m
orientations fairly and independently. Relative entropy in nats is
at most I ln 2. Under the latter law, conditional on a full adaptive
transcript, the unread bits remain fair and independent. The number
of unread pairs minus the errors on those pairs has conditional
log moment generating function at most m λ²/2, since each summand
is centred in [−1,1]. By Jensen applied to the likelihood ratio,
the true mean is at most I ln 2 / λ + m λ/2. Optimising λ gives
the last term. The transcript on inconsistent advice can be defined
by any total extension, for example caching answers and stopping
at the first impossible history.

An adaptive prefix of expected length a has I ≤ a by prefix coding.
For any uniform a(n) = o(n), take r tending to infinity sufficiently
slowly and b large enough that a(4br) = o(b). This is possible along
a subsequence by first fixing each r. Then the same limiting 1/4
bound applies to layouts chosen by that prefix under the same
uniform hierarchy constants. On this support b log₂ r preliminary
comparisons suffice to expose every partner, so the order of
quantifiers matters.

[PacketEscape.lean](../../LinearMatroid/PacketEscape.lean) verifies
the adaptive transcript and two-orientation charge for an unread
query. The representation, averaging, information estimates and
hierarchy application are written proofs. [The checker](../../scripts/check_packet_escape.py)
tests the ternary rank identities through 16 shifts and all
transversals through eight shifts.
