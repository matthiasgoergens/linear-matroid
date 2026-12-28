# How many mistakes can one packet really make?

[Packet crossing](PACKET_CROSSING.md) counted the packets that can
cause mistakes. Here we also bound the number of mistakes **within**
each packet by the connectivity of a different minor for each packet.
The choice of minors can use both orders, including comparisons the
algorithm never makes.

## A parameter between paired width and connectivity

Fix a cut A,B. Partition the ground set into ordered parts. The
*slice* of a part contracts all previous parts and deletes all later
parts. Write λ_i for the connectivity across A,B in slice i, the sum
of the two side ranks minus the whole slice rank. For integer b ≥ 0 put

    W_b(A,B) = max over ordered partitions of Σ_i min(b, λ_i).

This is an unweighted finite optimisation. W_0 = 0 and W_1 is the
[paired width](../structure/DELAY_PACKS.md#what-a-cut-measures) p.
In general W_b ≤ min(bp, λ). Indeed at most p slices contribute, and
the slice ranks of A sum to at most r(A) by diminishing returns,
likewise for B, while whole slice ranks telescope. A single slice
attains λ if b ≥ λ. Reversing slices proves dual invariance. Putting
contractions first and deletions last lifts every partition of a
minor, so the parameter cannot increase on minors.

Equivalently W_b is the largest rank of a minor partitioned into
ordered parts such that **in each slice the two sides are both bases
of size at most b**. The upper bound follows by minor monotonicity.
For the converse, within a slice contract a basis of A over B and
a basis of B over A. The two sets are jointly independent since the
second is independent even over all of A. Both sides now span, and
remaining rank is λ_i. Contract down to min(b, λ_i) and restrict to
one basis from each side. Apply these changes simultaneously by
[preprocessing slices](../structure/FLAT_PACKING.md#preprocessing-slices).

The improvement over both separate bounds can be large. For t ≥ 2
take a uniform rank-t² component split into two bases and t disjoint
parallel pairs across the cut. Then λ = t²+t and p = t+1, yet W_t = 2t.
The uniform component contributes positive connectivity in at most
one slice, the one straddling its rank. Each pair contributes at most
one in total. Connectivity adds over components and clipping is
subadditive. Separating the components attains these bounds.

## A pointwise prediction bound

Run the minimum-representative [packet algorithm](RUN_PACKETS.md)
with any nondecreasing caps. Write P for the true order and Q for
the conceptual final order. A node v with cap a_v contributes at most

    W_{a_v−1}(outside v, inside v)

to the total number of missed winners. Sum over nonroot internal
nodes. No assumption on P, the matroid or the branching is needed.

**Choosing witnesses.** For each promoted y (a Q winner that lost in
P), scan P starting with all strict Q predecessors of y already present.
The marginal rank of y starts at one and reaches zero strictly before
y in P. Take x to be the first row causing this drop. These are the
[canonical dots](../exchanges/INVERSION_MATCH.md). Thus P(x) < P(y),
Q(y) < Q(x), and all chosen rows are distinct. In fact, at fixed row
x its marginal over its P predecessors drops only once as the Q
prefix grows. We use the dots directly, without following paths or
assuming they are exchanges at the true basis.

Charge y at the unique step where its packet minimum crosses x,

    new(y) ≤ P(x) < old(y).

As in [packet crossing](PACKET_CROSSING.md#which-packet-pays), x lies
outside v and each output packet receives at most a_v−1 charges.
Unlike the triangle proof we need no maximality among reversed arrows.

**A slice for a charged packet D.** Write A for the outside and B for
the inside of v. Take the union S of the strict P prefix before D's
minimum and the strict Q prefix before D. Take T to be the union of
the P prefix through the last charged row of D in P and the Q prefix
through the end of D. These intervals S ⊆ T concatenate with gaps.
Indeed D stays contiguous in Q and the last charged row is earlier in
P than the next packet minimum, by consecutive grouping of old keys.
Thus the sets T−S can all serve as parts of one ordered partition at v,
inserting the gaps as extra parts.

**Counting the rows.** Set X = (T−S) ∩ A and Y = (T−S) ∩ B. Scan X
in P order from S, keeping the current set U. Just before a charged
row x with target y, write R for the union of the strict P and Q
prefixes before x and y respectively. Then

    U ⊆ R,                 R ∪ {y} ⊆ U ∪ Y.

The first inclusion holds by the choice of prefixes. For the second,
every additional Q label since the start of D belongs to D, hence
to B. All earlier outside P rows have already been scanned.
By the dot property x raises rank over R and fails to raise it over
R ∪ {y}. Thus it raises rank over U but fails over U ∪ Y.
Consequently each charged row spends one unit of the decreasing gap

    g(U) = r(U ∪ Y) − r(U).

The total available is g(S) − g(S ∪ X), exactly the connectivity of
this slice. Clipping at a_v−1 and summing proves the claim.

## A sufficient condition for exact linear comparisons

Use the regular hierarchy of [packet crossing](PACKET_CROSSING.md)
with original sizes s_h and 1 + log* s_h polynomial in 1+h. For
fixed 0 < β < 1 use a_h = max(1, floor(s_h / 2^(βh))). Suppose for
some C, γ > 0 at each nonroot height

    Σ_{v at height h} W_{a_h−1}(outside v, inside v) ≤ C n 2^(−γh).

Then every weight order admits exact optimisation in expected O(n)
comparisons. In particular this allows a mixture of many small
interactions and a few high-rank ones on the very same cut.

There is a subtlety on sparse calls. Decreasing the cap by m/n
need not decrease W proportionally. Instead, on an m-label minor
**skip all grouping below height H**, the least nonnegative integer
with C n 2^(−γH)/(1−2^(−γ)) ≤ m/96. Feed the surviving singletons
straight into the first remaining level, possibly the root. All W
bounds persist on the minor. The geometric tail pays for the error.

Put z = 1+log₂(n/m), so H = O(z). The first merge has m inputs,
grouping cost O(m(1+H)) since s_H/a_H ≤ 2·2^(βH), and shuffle
cost at most m times a polynomial in 1+H. If the root was reached
earlier, its height is at most H+1 and grouping is unnecessary.
After each grouped level h there are at most

    min(m, n/s_h + 4m/a_h) ≤ min(m, 9n 2^(−(1−β)h))

packets. Subsequent grouping and shuffle counts cost a polynomial
in 1+h per input packet in expectation, plus O(m) overall. Summing
to height O(z) and bounding the remaining geometric tail gives
O(m z^D) for fixed D, as in the [sparse estimate](RUN_PACKETS.md#pay-for-sparse-calls).
Fresh repair therefore costs expected O(n) in all. This is a
comparison bound with free unweighted computation.

## What is verified

[PacketSlices.lean](../../LinearMatroid/PacketSlices.lean) proves
the dot-to-gap charge and its telescoping bound for any subsequence
of rows satisfying the two inclusions. The construction of the slices,
the minor characterisation and the algorithmic corollary are written
proofs. [Finite checks](../../scripts/check_packet_slices.py) build
the prefix unions and test their nesting and rank bounds on every
Vámos order and 1,000 binary restrictions.
