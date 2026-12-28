# Predicting packet counts with a single sample

[Flipping one coin](PACKET_FLIP.md) replaces the worst-extension
packet error by the sum of expected errors on rounded orders of
the actual input. Under the old hypotheses it saves a factor log H
in the error term.

Take any matroid on n ≥ 1 labels, a partial order R of known
comparisons and a partition into p packets. Use cheap-first greedy
with strict keys. For each linear extension, count the minimum
number of winner bits to change to get a cheap prefix in each
packet, allowing any prefix lengths. Let e be the maximum of this
number over extensions. The exceptional labels can vary.

**Theorem.** Put B = ceil(log₂(2+log₂(n+1))) and
H = 1 + ceil(log₂ B). For each constant ε > 0 we can predict
a set of rank-many labels in expected O_ε(n) comparisons with

    expected missed winners ≤ εn + O_ε(e H log₂(2H)),

provided p ≤ C n/B for a fixed C (constants may also depend on C).
Both expectations hold on every fixed input. No condition on the
comparisons between packets, width or colouring is needed. Structural
computation can be exponential.

Thus a linear comparison preparation on every instance giving this
packet count and e ≤ c n/(H log₂(2H)) for sufficiently small c
would give the general conjecture by [fresh prediction](../repair/PREDICT.md).
The same conclusion holds with this bound on expected e. We have
not found a universal preparation. In particular the requirement
on *all* extensions is stronger than knowing the real order has
few exceptions.

The previous [simultaneous witness](PACKET_SPLICE.md) paid for a
colouring of the conflicts. We avoid the colouring by analysing
many nested samples while **computing only the last one**. We
also replace the log n scale in the required average packet size
by a double logarithm using a submodular count query.

## What the algorithm sees

Choose h ≥ 0, let D = 2^h and fix a constant A ≥ 1. Refine each
packet arbitrarily into pieces of size at most AD (take A integral).
There are at most p' = p + n/(AD) pieces, now called packets.
Restricting a prefix to pieces gives prefixes, so e remains an
upper bound. Choose public IDs respecting R.

Sample labels independently at rate 1/D. For each label z locate
the last sampled label no dearer than z in its packet, if any.
Give z the **latest** of these keys over its closed R-downset,
using a common bottom key if none exist. This is its timestamp.
Order by timestamp, breaking ties by ID. This order extends R.

Find the number of greedy winners in each packet in this proxy
order. Return that many cheapest actual labels per packet by
ordinary selection. The counts sum to the rank. If h = 0 we can
instead simply return the exact proxy answer.

### How to avoid sorting the sampled keys

Compare each sampled label to all labels in its own packet.
Expected cost is at most An. The downset maxima are a single
[batch of set maxima](../../THEORY.md#verification-and-sampling) on at
most n keys and n sets, in expected O(n) comparisons. We know
the label supplying each timestamp and hence the equal-key groups.

If there are k distinct timestamps including bottom, take the
submodular function on the k groups that assigns to a set the
rank of its union. Submodularity follows from disjointness of
the groups. Its greedy increments count proxy winners by timestamp.
Use [one joint forest](../batches/JOINT_FOREST.md#a-single-submodular-problem)
at expected cost O(kB+n). A unary code for the counts costs at
most n+k bits. Conditional on the groups this is an ordinary fixed
submodular problem on the actual sampled keys. Bottom comparisons
are free.

These counts determine even the identities of the winners. Among
bases with these counts minimise the sum of the public IDs by
unweighted enumeration. To see uniqueness, give each timestamp a
primary cost equal to its hidden rank multiplied by n+1 and each
label a secondary cost equal to its ID in 1,…,n. All costs are
distinct, so the greedy minimum basis is unique. Its primary sum
is fixed by the counts. Therefore only the ID sum matters in this
enumeration. In particular no oracle comparing sums is needed.

Since E k ≤ 1+n/D, the full cost including selection is

    O(An + n + (1+n/D)B).

## Hidden orders and the cost of one step

Couple the final sample to h independent rounds of fair thinning
starting from every label. For each z let U(z) be the union, over
all a ≤_R z including z, of the actual packet prefixes through a.
These sets are fixed **before** sampling. They are nested along R.
The timestamp at each stage is precisely the maximum sampled key
of U(z), or zero using positive ranks. Initially this is the true
key. Write f and t for the fine and coarse timestamps of one step,
so t ≤ f. Both orders use the same public tie break.

In one packet start a new chunk at every coarse sampled label,
including the initial unsampled run as its own chunk. Let d be
the largest chunk length. For every coarse winner y at packet
position j > d, pair it with the label x at position j−d, using
actual packet positions. The chunk start at or before y is strictly
after x. Thus

    f(x) ≤ actual key of x < t(y).

Targets are distinct, and donors are distinct. Call the transfer
bad if x loses in the fine order. If a packet's winner count
increased, the increase is at most d plus its bad transfers.
These pairings, the winners and the chunks are for analysis only.

### A bound that survives many labels sharing one timestamp

Fix an integer K ≥ 1. For each y list the fine sample in U(y)
in decreasing actual order. Call y exceptional if the list has
at least K entries and all first K disappear in this step.
Conditionally on the fine sample, the expected number of exceptions
is at most n 2⁻ᴷ. This counts *all* labels before selecting donors.

For nonexceptional y, there are fewer than K distinct values

    f(z) > t(y)  with  z ≤_R y.

Indeed each such value comes from the fine sample in U(y) and
lies above its highest survivor. Even if there are thousands of
predecessors with a common value, that value costs just once.

Fix both samples. Colour distinct fine times independently red
with probability 1/(2K). Select a nonexceptional bad transfer
(x,y) if f(x) is red and none of the displayed values for y is
red. Since f(x) < t(y), a union bound conditional on red at f(x)
gives selection probability at least 1/(4K).

All selected errors have a **single simultaneous witness**.
For their target set X put

    s(z) = max({t(z)} ∪ {f(x) : x in X and x ≤_R z}).

This is monotone on R with t ≤ s ≤ f. At selected targets s = f,
so all fine predecessors remain predecessors. At selected donors
s = t by the red test, so all new predecessors were already coarse
predecessors. Fixed ID tie breaking is important in both statements.
By diminishing returns the targets still lose and the donors still
win. Each target precedes its donor. No target can also be a donor
since its two required decisions would disagree. Hence we have
disjoint loser-before-winner pairs inside packets in a single legal
order. At least one endpoint per pair must be changed to obtain
prefixes. At most e transfers can have been selected.

Taking expectations over the proof colours and then the thinning,
the expected number of bad transfers per step is at most

    4Ke + n 2⁻ᴷ.

## Paying for all chunk lengths

At step j the sample rate is 2⁻ʲ. In a packet of size s the sum of
squared chunk lengths counts ordered pairs in the same chunk.
Two positions at distance a share a chunk exactly if the a positions
after the first through the second are unsampled. Thus

    E d² ≤ s + 2s Σ_{a≥1} (1−2⁻ʲ)^a ≤ 2s·2ʲ.

Cauchy–Schwarz over packets gives expected sum of maxima at most
√(2np'·2ʲ). Summing the geometric series over j = 1,…,h gives
at most 5√(np'D). There is no factor h on this term.

The sum of positive changes from initial to final packet counts
is at most the sum of positive changes in all steps. If we take
the final count as a prefix length in each real packet, the total
number of false positives is at most those increases plus e. Indeed
for a packet with actual count r, nearest prefix length a and final
count g, at most the false positives of the reference prefix plus
max(0,g−a) are selected incorrectly. The excess of r over a is at
most the reference false negatives. False positives and misses
agree globally because the output size is the rank. In all,

    E misses ≤ 5√(np'D) + h n 2⁻ᴷ + (1+4Kh)e.                 (1)

For the theorem choose A sufficiently large in terms of ε and
D the largest power of two at most δB for sufficiently small
constant δ depending on C and ε. If δB < 1 take D = 1 and use
the exact proxy. Otherwise p'D ≤ (Cδ+1/A)n. Choose K at least
log₂(2H/ε), rounded up and at least one. This proves the claim.

### Exact packets

When e = 0, the original [packet shift](PACKET_SHIFT.md) can
also use the count query in place of sorting its maxima. In each
round there are at most 8p+1 distinct keys. Use set maxima on
the release values, with bottom and shifted keys represented by
their source labels. With m labels left the cost is expected
O(m+pB). Retire the certified labels and repeat until m ≤ 8p,
then use the joint forest on the ordinary residual matroid.
The round count is O(1+log₂(n/p)), giving

    O(n + p B (1 + log₂ B))

expected comparisons, since log₂(n/p) ≤ log₂ B + O(n/(pB)).
This variant is exact on the original instance. It does not need
a packet preparation on arbitrary minors. The first theorem instead
gives a predictor with a smaller packet-size requirement.

## Verification

[PacketAnchors.lean](../../LinearMatroid/PacketAnchors.lean) checks
the source of blocking times, the common-order greedy implication
including ties, compatibility and the red probability arithmetic,
the count movement inequalities and the final prefix conversion.
[PacketSplice.lean](../../LinearMatroid/PacketSplice.lean) supplies the
clock construction. Sampling, second moments, implementation of
the count oracle and overall composition remain written arguments.

Run `python3 -B scripts/check_packet_anchors.py`. The checker computes hidden
orders for verification, exhausts red choices on erroneous target
times, and reconstructs the final greedy basis from counts and IDs.
It uses enumeration, not the comparison-efficient count solver.
