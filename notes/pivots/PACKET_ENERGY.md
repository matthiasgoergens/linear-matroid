# Fair comparisons can keep paying for the wrong optimum

[Changing the competitors](PAIR_SWITCH.md) defeats the coarse rank bound on general binary slices, even for pair tests.

Does the signed budget B in [signed splits](SIGNED_SPLITS.md) follow
automatically from the cleanup payoff and small final disagreement?
**No.** There are fixed binary matroids, a prior and a prescribed
balanced refinement for which

* only o(n) labels have odd split parity, on every input,
* the cleanup inequality (1) there holds for every fixed R ≥ 4000
  on sufficiently large examples,
* the comparisons alone cost Θ(n log log n), and B = Θ(n log log n).

Every comparison learns a fresh fair bit about the **current**
optimum, dropping the sum of conditional variances by exactly 1/2.
The construction even attains the order of the largest possible B
for packet thresholds of this depth, as shown below. The original
answer is public, so this is a limitation of the accounting test.
Maximising cleanup at the root could simply finish. We do not force
the traversal on an optimiser.

## A binary matrix for a whole family of orders

For m a power of two, pair consecutive column IDs. Send one member
of each pair to a low list and one to a high list, preserving pair
order in both. Recurse independently on the lists and concatenate
low then high. Stop at one label. This is the [paired order](../lower-bounds/MATCHING_ADVICE.md)
on singletons. The family is closed under reversing the result.

There is a single invertible binary matrix Tₘ such that **for every
paired order and every r**, the first r columns in that order are
independent on just the first r rows. Start with [1]. For each
column v of Tₘ make two consecutive columns of T₂ₘ,

    (v,0),   (v,v).

For r ≤ m the first r columns use distinct pairs and the upper
rows work by induction. For r > m the first m columns give an
invertible top square. Add to each further column its mate in
the first m. Its upper part vanishes and its lower part is the
corresponding v. Induction on the high list proves the claim.

## Implementing a sequence of packet quotas

Arrange packets left to right, scan whole packets from right to
left, and use an ordered binary tree down to packets. At a node
the slice contracts all earlier packets in **left-to-right** order
and restricts to the node. Inside that slice still scan from right
to left. Assign each packet a quota at each node on its path.
At a split let quotas on the left only increase and those on the
right only decrease, by equal total amounts. Quotas are integers
between zero and packet size.

First build columns so that in each packet, modulo all earlier
**scan** packets of its slice, the first q coordinate columns are
independent and the others are zero, for the quota q there.
This is a strengthened form of [binary gluing](REFINEMENT_HISTORY.md#the-matching-test).

At a leaf use independent units followed by zeros. Take the direct
sum of the child representations. Pair off the coordinate indices
that become winners on the left with those that cease to be winners
on the right when descending. To build the parent, add each matched
left column x to its paired right column y. Restricting to the left
or contracting it on the right recovers the children. During the
parent scan, y's old part was zero modulo earlier right packets.
Inductively, after each right packet the span is the old right span
plus exactly the left directions injected so far. Those directions
are independent since they belong to the left scan basis. At a left
packet, all injected directions are already present. They remove
exactly their own indices from the old independent coordinate prefix.
Indeed the old winners of all left packets together are independent
and the old zero residues stay zero. This proves the property at
the parent. The construction works simultaneously at all nodes.

Now mix coordinates by any invertible matrix within each packet.
This preserves the full packet spans, hence the same quotients.
If the matrix has the first-q property just proved, greedy takes
precisely the cheapest q labels in that packet. In particular all
of this can be done over the binary field for paired orders.

## A sequence of median tests

Use m = 2^l, h = m−1, k = m² and k^h packets of 2m labels each.
The total size is n = 2m k^h. Write a packet index as h base-k digits.
The balanced tree reads the bits of the digits most significant first.

In each packet the first m labels come before the last m. The lower
half has a random paired order with independent fair routing coins.
The upper half copies the reversed order on corresponding labels.
Use independent draws across packets. Mix by two diagonal copies of
Tₘ. Thus all quotas from 0 to 2m take exactly their true prefix.
The root quota is m everywhere.

List all internal cuts of the m positions, breadth first in the
balanced median tree, for example 4,2,6,1,3,5,7 for m=8. At the
stage for cut r, process one digit by the [path transfers](SIGNED_SPLITS.md#binary-paths-with-almost-complete-cancellation).
In detail, skip packets with any previous digit 0 or k−1. For fixed
remaining digits other than the current one, there is a line of k
active packets, all initially at quota m. Move m−r units from digit
i to i−1 for i=1,…,k−1 at the binary split first separating those
digits. Moves within that split are disjoint. The donor is on the
right and the recipient on the left. At the end of the stage
interior digits have returned to m and endpoints take no further
part in transfers.

Just before the last bit of this digit is split, every even boundary
has been processed and every odd boundary is pending. Each interior
packet has quota r or 2m−r. The former takes the first r labels in
the lower half. The latter rejects precisely the upper copies of
those first r labels. In either case it exposes the same test.

## Count the variance twice

Use only packets whose digits are all interior. Their fraction
is (1−2/k)^h = 1−o(1). For the current median cut r the list to
partition in each such packet is known from previous cuts. Compare
the two lower labels in every routing pair of this list. A fresh
fair coin decides which goes low. Exactly two conditional membership
probabilities move from 1/2 to 0 or 1, either on those labels or
their upper copies. The other half is constant at the current quota,
and other routing pairs have independent coins. Thus every question
costs one comparison and buys 1/2 variance drop. No comparison is
needed in endpoint packets.

After the final stage force the first m labels in every packet and
reject the rest. This is correct on every interior packet. Both
the number of odd labels and the local errors at this final batch
are at most n[1−(1−2/k)^h] = o(n). In fact the guesses give the
public root answer exactly. The final batch only decreases variance.
The total comparison count is

    C = (k−2)^h · (m/2) log₂ m,

since each of l routing levels uses m/2 questions per surviving
packet. Hence J ≥ C/2 and 2C/R ≤ 0.001 J at R ≥ 4000. This proves
the claimed payoff for large m.

On every surviving label there is a single segment. Its endpoint
probabilities agree and the final forcing changes nothing. Therefore
its signed split sum is minus its sum of comparison jumps. The
expected square is the sum of the expected squared jumps by the
[conditional square identity](SIGNED_SPLITS.md#comparison-cost).
Summing over surviving labels gives **exactly C/2**. Other labels
receive no comparison information by independence and their splits
telescope, contributing at most n more. Since log₂ n = Θ(m log m),
both C and B have order n log log n.

## An upper bound for any fixed packet schedule

For any fixed tree with D split levels, no forcing until the end,
and local membership always given by a packet rank threshold from
a fixed list along each label's path, one has

    B ≤ 2n + n ln(D+2).

The prior may correlate packets arbitrarily. For a label x there
are at most D+2 different bit histories as its within-packet rank
varies, even if thresholds oscillate. On any comparison, its current
bit is a function of that history. For probabilities p,q of this
bit before and after the comparison, the conditional expectation of
2(q−p)² is at most the expected drop in entropy of its history in
nats. Indeed binary entropy has second derivative at most −4,
and the conditional entropy of the rest given this bit cannot
increase on average. Endpoints follow by continuity. Sum over
comparisons on the path to get Vₓ ≤ ln(D+2)/2. There are no
intermediate resets. Just before final forcing the signed split sum
is the difference of two probabilities minus the comparison sum.
Its expected square is at most 2+2Vₓ. This proves the bound. Here
D = h log₂ k, so the example attains its order of growth.

[Lean](../../LinearMatroid/PacketEnergy.lean) checks independence
of paired prefixes over GF(2) in the recursive matrix, the fair
walk second moment and comparison payoff arithmetic. The packet
gluing, entropy and asymptotic arguments are written proofs.
Run `python3 -B scripts/check_packet_energy.py` for all 4,096 paired
orders at m=8 and smaller sizes, exact posterior variance sums,
and binary elimination at every frontier of small glued examples.

## How to escape this example with approximate tests

Here is a positive statement even for adaptive quotas. Partition each
fixed packet of size s into b consecutive rank bands of sizes differing
by at most one (allow empty bands). The hidden band Zₓ of each label
has entropy at most ln b. At a public transcript choose a quota in
each packet, and hold it fixed during an arbitrary comparison experiment.
Write Yₓ for membership at that quota and Aₓ for the bit obtained
by rounding the quota down to a band boundary. Write J for the sum
over labels of expected squared posterior jumps of Yₓ from the start
to the end of this experiment, conditional on its starting transcript.

Repeat any finite number of times, carrying the full transcript forward.
With fresh J at each step we have

    E Σ_steps (max(0, √J − √(n/b)))² ≤ (n/2) ln b.

Indeed at most floor(s/b) labels in a packet can disagree with
rounding, since only a proper prefix of one band was omitted.
The squared L² norm of the posterior jump for the vector Y−A is
at most its conditional second moment, at most n/b. The triangle
inequality gives the stated lower bound inside the sum on the
squared jump for A. Each Aₓ is a public function of Zₓ at the start
of the step. So twice that squared jump in expectation is paid by
the drop in the sum of conditional band entropies, as above. The
potential telescopes even when the next quota depends on the outcome.

For instance, all experiments with J ≥ 4n/b **together** earn
at most 2n ln b expected variance drop. For experiments on a public
subset of whole packets use their size in place of n in the threshold,
keeping the same global budget. One cannot substitute an arbitrary
subset of labels for whole packets, since it could consist entirely
of labels near the cut.

This suggests asking for a gain on a constant fraction of a packet
before refining it. There is no guarantee such gains exist. The
example spends most of its work on ever thinner slices of each packet.
The argument controls the cost of large gains, with no bound on the
sum of the small ones or on the error of ignoring them all.
