# One binary matroid can change the competitors at every stage

The [coarse rank bound](PACKET_ENERGY.md#how-to-escape-this-example-with-approximate-tests)
limits large posterior gains when a packet always answers rank thresholds.
It fails for general slices, even if each test consists entirely of
disjoint pairs. Here are two versions.

* A fixed sequence of d tests can earn a quarter unit of variance per
  tested label at **every** stage, with just one comparison per packet
  per stage. In particular the total variance gain can be Ω(n log n / log log n).
* With a longer fixed menu and adaptive choice of which tests to run,
  every pair can require its own comparison, even on average. For any
  fixed b > 32 the sum of the large gains in the coarse rank bound is
  superlinear, and so is the comparison cost.

Both examples have public root answer and o(n) endpoint disagreements.
They obstruct paying for a prescribed traversal. An optimiser can skip it.

## Programming arbitrary pairings

Choose any list of h perfect matchings on m labels, m even. Use k^h
packets of 2m labels, k a power of two at least four. As in
[packet energy](PACKET_ENERGY.md#a-sequence-of-median-tests), scan
packets right to left. In each packet use two consecutive copies of
the same hidden order. Start at quota m. At stage j use digit j and
transfer m/2 units along every active path edge. A packet is active
if no previous digit was an endpoint. The balanced tree splits down
to packets, reading one digit at a time in binary.

At the frontier immediately before the last bit of the digit, each
interior packet has one half at full or zero rank and the other half
at rank m/2. We can arrange that **the latter takes the earlier member
of each pair in matching j**, simultaneously for every order, in one
fixed binary matrix. At the end of the digit all interior packets
return to taking their entire first half. Endpoint packets stay at
their last test forever.

Here is the construction in detail. At each packet consider its
columns modulo previously scanned packets in its slice. For a
half-rank test, the desired columns in this quotient are equal within
pairs and independent across pairs. In temporary coordinates use
m/2 independent columns followed by m/2 zeros. To convert to real
labels send columns uᵢ,vᵢ in the two groups to uᵢ,uᵢ+vᵢ at pair i.
This map is invertible, and preserves both full and zero rank.

Build upwards from the packet leaves. Use independent columns for
full halves, zeros for empty halves and the desired pair columns for
halves frozen at a test. For one digit, first undo its pair map on
both halves of every packet active at its start. At the bottom of
the digit these halves are full, empty or frozen at this digit's test.
Hence in temporary coordinates all have independent prefixes and
zero residues thereafter. Apply the [coordinate gluing construction](PACKET_ENERGY.md#implementing-a-sequence-of-packet-quotas)
up the binary levels of this digit. Inactive packets need no changes
or transfers. Equivalently one can temporarily undo their frozen pair
maps too. Finally restore the pair maps. Every intended test within
the digit now works. All descendants below the digit retain their
actual representations up to the usual restrictions and contractions,
because the inverse and forward coordinate changes cancel there.
In particular a change made for an earlier digit does not overwrite
a later pairing. This completes the induction.

Use only packets with all digits interior. With k ≥ h² their number
N = (k−2)^h satisfies 2mN = (1−o(1)) n as h grows.

## A fixed schedule with a fresh bit at every label

Let m = 2^d, h = d. In each packet independently draw a uniform d-bit
word z. Order labels v by the integer v XOR z. Matching j joins labels
differing only in bit j. Its winners are exactly those with vⱼ = zⱼ.
One question reveals zⱼ, independent of all previous questions.
Thus J = Nm/4 at every test on these N packets. Taking k the next
power of two at or above max(4,d²) gives log n = Θ(d log d), proving
the claimed rate. This example also rules out bounded entropy per
label as a general explanation. Even if the decoder knows the packet
and label, its answers at the d half-rank tests (using the relevant
copy each time) recover all d independent bits up to public flips.
For mean bit error δ < 1/2 a description needs at least
d(1−H₂(δ)) bits of entropy, by the chain rule and concavity of binary
entropy applied to the error vector. If each copy has a separate
description use the pair of descriptions. This concerns decoding
from fixed descriptions without the evolving comparison transcript.

## Independent bits at every pair

Use m = 2^d and a fresh random [paired order](PACKET_ENERGY.md#a-binary-matrix-for-a-whole-family-of-orders)
in each packet. Each of d routing rounds partitions all current lists
into their low and high sublists. Before a round, the lists are public
from earlier rounds. Consecutive pairs within all lists together form
a perfect matching. Their outcomes are m/2 independent fair coins.

For each round place all perfect matchings in a fixed sequence of
stages. Thus h = d (m−1)!!, finite and independent of the hidden order.
Each packet chooses the stage corresponding to its known matching at
the start of the round. Skip the other tests on this packet. At each
stage run one experiment on just the packets choosing it, comparing
every designated pair. With a packets participating the conditional
gain is J = am/4 on 2am labels. For b > 32 the coarse rank expression

    (max(0, √J − √(2am/b)))²

is at least J/4. Summing gives at least Nmd/16, superlinear in n.
The comparisons cost Nmd/2. Even if an oracle groups the right tests
for free as a function of previously learned outcomes, reporting all
d rounds exactly requires Nmd/2 expected binary comparisons when the
solver must itself produce the successive answers from the order.
Indeed the responses determine that many independent fair coins, by
reconstructing the lists round by round. There is no free side channel
revealing the groups in advance.

This example defeats a rule that permits large gains on **selected
whole packets**. It leaves open charging gains measured against the
size of a whole current slice, or against the original optimum.
The latter would earn zero here. In particular we have no lower
bound on the cost of making a profitable bet on the original answer.

[Lean](../../LinearMatroid/PairSwitch.lean) checks the coordinate
involution, kernel of the pair test, routing inversion and bit decoding.
The embedding induction and information estimates above are written
proofs. Run `python3 -B scripts/check_cube_slices.py` for elimination
in all slices of small examples, including all 16 paired orders on
four labels and all three possible matchings.
