# Move a packet earlier by paying for its last few labels

The [two-pointer method](../batches/REFRESH_SCREEN.md) needs the hidden blocks
to occupy short intervals in the true order. Here they can be
arbitrarily long. We count only the comparisons **inside** a block
in the transitive closure P of the transcript. Long paths through
other labels count too.

Use strict cheap-first priorities. Set H = 1 + log* n,
L = ceil(H log₂²(2H)). Fix integers 1 ≤ b ≤ d ≤ n. In any hidden
partition into consecutive blocks W, let V_W consist of the labels
with at most b weak predecessors and at most b weak successors
**inside W** in P. Count the label itself both times. Put

    z = n − Σ |V_W|,       s = Σ σ(V_W),

where [simultaneous switches](../lower-bounds/SWING.md) are tested on the full
original instance. The algorithm needs only b and d. In fact the
sets W can be disjoint with overlapping spans if we count neighbours
in their full true spans and include unassigned labels in z.

**Prediction theorem.** In O(n + nL/d) expected additional weight
comparisons, predict the minimum basis with expected Hamming error

    ≤ z + d s + (2b+1)n/d.                                   (1)

These are membership bits, with no requirement that the mask be
independent. All unweighted work is free. The prediction works with
any number of hidden blocks and no bounds on comparisons across them.

For example, let B = ceil(L log₂(2L)). With bounded b, z = O(n/B)
and s = O(n/B²), **exact optimisation costs expected O(n)**
on this single transcript. Use d = B and [repair](../repair/REPAIR_FRONTIER.md),
sorting for the finitely many small sizes with B > n. No hypothesis
is made on any minor. More generally for s = O(n/L) and bounded b,
z = O(n/√L), use d near √L and [sample potential](../repair/SAMPLE_POTENTIAL.md)
for exact O(n √L log₂(2L)). Both examples allow arbitrarily large
blocks. The first also applies for growing b with d near bB and
s = O(n/(bB²)) when bB ≤ n.

## The prediction

Sample S at rate 1/d independently. For y in S take its packet
of weak predecessors ↓y in P. Put the last b labels of **each**
packet in a common reserve R, or the whole packet if shorter.
An item used by many packets is paid for once. Key each packet
by the true maximum of ↓y minus R. Ignore empty remainders.
Different packets can now have the same key.

For an unsampled x predict a loss if x is spanned by

    Aₓ = R ∪ Dₓ ∪ ⋃ {↓y : y ∈ S, ↓y minus R strictly before x},

where Dₓ contains the strict P-predecessors. Run a second copy on
the reversed dual with the same sample and its own reserve to
predict wins. Make either choice on conflict and an arbitrary
choice on silence or sampled labels.

**Every false loss spends one unit of reserve rank.** All of Aₓ
lies in R plus the true cheaper prefix. Hence a flagged label loses
when R is contracted first, counting reserve labels themselves as
skipped. Every free winner in this scan also wins originally by
diminishing returns. The difference in counts is exactly rank(R).
Thus even if all tests use all of R, the total number of false
losses is at most rank(R) ≤ b|S|. The dual pays another b|S|.

**Why local rules suffice.** For x in V_W outside the sample, take
a last rule naming x with partners in S ∩ V_W. By
[redirection](PACKET_THRESHOLD.md#pack-a-downset-under-a-single-key)
x is spanned by Dₓ plus the partners' packets, even for an impossible
premise. For each partner y, all members of ↓y at or after x lie
inside the span of W and number at most b. All went into R.
Thus Aₓ includes every required packet. We flag x even if the
premise itself was false. First rules work in the reversed dual.

Call a label uncovered if no rule in either direction names it
using other sampled partners in V_W. This ignores its own sample
coin. The uncovered sampled labels in V_W are switchable by the
[extreme rule lemma](../prices/SWING_INSERT.md#two-tests-against-a-sorted-list).
So the expected total number uncovered in these sets is at most
ds. Every remaining unsampled mistake charges a false flag. Adding
z and the expected sample size proves (1).

## Implementing the tests without ordering the sample

Use [unordered batched selection](../batches/BATCH_SELECTION.md) for the last
b members of each sampled packet. The total requested size has
expectation at most bn/d ≤ n. Thus the cost is expected linear by
concavity. Find all remaining packet maxima in one set maxima batch.

Contract R and group the remaining packets by their new keys,
taking unions on ties. Use the [sampled packet solve](PACKET_THRESHOLD.md#pack-a-downset-under-a-single-key)
to obtain a basis tagged by these new keys. Repeated occurrences
of a ground label need only its cheapest key, obtainable by one
set minima batch. There are at most n remaining occurrences.
Splitting large groups into chunks of L gives cost O(n + L|S|)
in conditional expectation. The solver works for arbitrary packets.

For each unsampled x insert a test packet ↓x with x last, immediately
**before** any group keyed by x. Its last bit is zero exactly on
the loss test, by prefix spanning. This includes loops after
contraction. Use the [truncated jump and overflow algorithm](PACKET_THRESHOLD.md#truncate-and-handle-the-few-overflows-together)
with cap d². Delete groups with key greater than **or equal to** x
when computing the insertion bit. Equality needs no comparison.

Why does the overflow bound still apply? The new packets depend
on the coins and a direct own-coin identity for them would be
unjustified. Instead let U be the union of the original ↓y for
sampled y cheaper than x, and T the reserve plus all packets at
new keys strictly cheaper than x. Then U ⊆ T since moving to
the maximum of a subset can only advance a packet. Thus the gain

    r(T ∪ ↓x) − r(T) ≤ r(U ∪ ↓x) − r(U)

bounds the jump budget from above by an **original** packet gain.
That original gain ignores x's coin. Its sum on sampled labels
telescopes to at most n. The expected sum on outsiders is therefore
at most (d−1)n, just as in the original analysis. This gives expected
linear cost for all insertion bits and completes the proof.

## Budget by label and test even the sample

Before the coins choose arbitrary public probabilities pᵧ and
nonnegative integer allowances b⁻(y), b⁺(y) for the two trims.
Write C = Σ pᵧ (b⁻(y)+b⁺(y)). Assume C ≤ n. Sample the partners
independently and run the tests on **every** label. For each x
call a partner y ≠ x usable for a last rule if at most b⁻(y)
members of ↓y are at or after x. Use the reversed definition for
first rules. Let u be the expected number of targets having neither
kind of rule with all partners usable and sampled. Then

    E Hamming error ≤ u + C,
    E comparisons = O(n + L Σ pᵧ).

For example if every target except e labels has a collection of a
rules with pairwise disjoint usable partner sets each sampled in
full with probability at least h, then u ≤ e + n exp(−ah). Either
polarity can occur. This counts premises even when they fail in
the actual order. There is no block requirement. In the block
proof one can use individual allowances to define V_W and uniform
pᵧ = 1/d, giving u ≤ z + ds. The error argument charges even a
sampled target's wrong flag to the reserve rank. In particular one
can drop n/d in (1) by testing the sample.

Here are the implementation details for rare or never sampled
partners. Independently sample every label again at rate 1/L
for the packet solve only. Give these extras zero trim. Include
all original and extra packets in the scan, with the same common
reserve as before. Extra packets can only add flags and the
false-flag proof still applies. If x is in the reserve, flag it
immediately. Otherwise its own packet, if present, still contains
x and is keyed at x, so it is excluded by the strict cutoff.

Use jump cap L². For **every** target the insertion gain is at
most its original gain against strictly earlier extra packets
alone, by the same inclusion U ⊆ T. That original gain ignores
the target's extra coin. On extra samples the original gains
telescope to at most n. Hence the expected sum on all labels is
at most nL. For the jump bill, conditional on m distinct keys,
the bound is O(m log₂(2+nL⁴/m)). If Σ pᵧ is large, this is still
O(n + Lm) by splitting the logarithm. The overflow count has
expectation at most n/L. The overflow batch with expected key
and target count v ≤ Σ pᵧ + 2n/L costs O(v log₂(2+nL/v))
by concavity, again within budget. Unordered trimming costs
expected O(n) since C ≤ n.

## Trim only a basis

**Strengthening.** In the definition of V_W replace the weak
predecessor count by the rank of those predecessors, and the weak
successor count by their rank in the dual. All the bounds above
still hold. In the more general usable-partner test one may likewise
charge the rank of the late part of ↓y or the dual rank of the
early part of ↑y. These are bounds for analysis. The algorithm
needs neither the blocks nor a rank oracle on unknown price prefixes.

For each y choose any basis Jᵧ of ↓y by free unweighted computation.
Trim the last b members of Jᵧ, including fewer if necessary. Put
their union in R. Use Jᵧ minus R in place of ↓y minus R for the key
and packet. Continue to use the full Dₓ for the target test.
For any late suffix of ↓y of rank at most b, Jᵧ contains at most
b members there by independence. Thus the remaining representatives
are all earlier than x on the promised partners. Their union with
R spans the full packets needed by the rule.

This works simultaneously on every union of packets with every
background because replacing one set by a basis preserves rank
after adjoining an arbitrary set. In particular, in the overflow
proof U need only lie in the closure of T. The gain inequality
follows by adjoining U to T before using diminishing returns.
The false-loss proof uses only actual representatives, so every
tested element outside R and Dₓ is strictly cheaper. For the
extra sample used in the variable-budget version one may keep
the full untrimmed packets as before.

**Conditional ranks.** Fix any public core Kᵧ ⊆ ↓y and choose Jᵧ
by extending a basis of Kᵧ. If Kᵧ is entirely earlier than x,
the number of representatives in the late suffix A is at most

    rank(Kᵧ ∪ A) − rank(Kᵧ).

They are independent over the core. One basis can respect every
core in a public nested family by successive extension. In particular
take any linear extension of P and use its prefixes inside ↓y.
The analysis may choose a different eligible core for every target.
For instance a large independent late set can cost zero if each
member has a parallel mate in the earlier core. The reversed dual
gives the same choice for first rules.

## Scope and checks

With no comparisons and a single balanced uniform matroid, a set
of half the ground can switch. Splitting into smaller consecutive
blocks does not help since every subset of that size can switch.
So (1) alone gives no general sublinear error guarantee. The useful
tradeoff is between suppressing switches and avoiding too many
within-block predecessors and successors.

[TrimPacket.lean](../../LinearMatroid/TrimPacket.lean) proves the global
false-loss charge, the rule implication from packet availability,
replacement under arbitrary backgrounds and the conditional rank bound.
The preparation, sampling, and comparison analysis are written proofs.
[Finite checks](../../scripts/check_trim_packet.py) exercise both orientations and
all samples on small binary instances. They compare the jump scan
against direct rank tests, including reserve contraction and tied
packet maxima, and check the rank charge and gain domination. Both raw and basis
packets are tested on all targets, including sampled ones. They
do not measure comparison cost.
