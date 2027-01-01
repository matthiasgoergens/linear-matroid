# One flipped coin witnesses a packet error

[Stratified replay](STRATA_REPLAY.md) removes the colouring assumption for exact optimisation from one imperfect packet preparation under arbitrary prior comparisons.

[One restoration across overlapping blocks](BLOCK_RESTORE.md) bounds promotions directly and allows the witnessing block to change with the sample.

[Grouped prediction](../general/KEY_SEAL.md#the-same-substitution-for-packets)
reduces the required average packet size to order H² log₂(2H) and
the number of thinnings to O(log(2H)) for H = 1 + log* n. Below
we use the original parameters.

The [packet predictor](PACKET_ANCHORS.md) can be analysed using only
orders generated from the **actual input**. We save the factor log H
even under the old worst-extension hypothesis. The algorithm is unchanged.

Write B = ceil(log₂(2+log₂(n+1))) and H = 1 + ceil(log₂ B).
Given at most Cn/B packets, for fixed C and ε > 0 we can predict a
rank-sized set with expected O(n) weight comparisons and

    expected missed winners ≤ εn + e₀ + 2 Σ_{j=1}^h E eⱼ,       h ≤ H.

Here e₀ is the fewest changes to make the true greedy winners a
cheap prefix in each packet. At stage j we retain each label with
probability 2⁻ʲ and round priorities down as below. In the resulting
greedy answer, eⱼ is the **fewest labels to discard** so that within
each packet no loser has a strictly earlier timestamp than a winner.
Tied timestamps need no correction. These costs are for analysis.
The procedure sees neither the true answer nor the intermediate ones.

Thus it suffices to prepare packets with small *sum* of expected errors
on these particular scales, on each input. Bounding errors by e in
every extension of the comparison transcript implies the simpler bound
εn + (1+2H)e, improving the previous εn + O(H log(2H)e).
With sufficiently small ε and e ≤ c n/H for sufficiently small c on
each minor, [prediction and repair](../repair/PREDICT.md) give exact expected
linear comparisons. We have no general packet construction.

## What is sampled

Use strict cheap-first weights w and public IDs respecting the known
partial order R. For each z let U(z) be the union of the true packet
prefixes through all weak R-predecessors of z, including z itself.
For a sample S the clock is

    t_S(z) = max {w(a) : a ∈ S ∩ U(z)},

using zero below all real keys. Scan by (clock, ID). This extends R
by nesting of the pools. The full sample gives the true order.

Put D = 2^h. First refine packets arbitrarily to size at most AD, for
an integer constant A. Let p' ≤ Cn/B + n/(AD) be the resulting count.
Use these pieces for the pools and errors throughout. Any prefix bound
valid in every extension for the original packets still holds, by
restriction. For the input-specific bound the proxy orders must be
defined **after** refinement.

Compute just the last proxy. Return in each packet as many cheapest
real labels as the proxy selects there. The [unsorted count
algorithm](PACKET_ANCHORS.md#how-to-avoid-sorting-the-sampled-keys)
costs expected O(An + n + (1+n/D)B) comparisons. It compares each
sampled label within its packet, finds the downset maxima together,
then recovers greedy from counts for a submodular function on the
timestamp groups. All structural computation is free.

## Force one key, separately for each pair

Generate the samples in the proof by repeated fair thinning. Fix the
fine sample F before step j. Write f for its clock and t for the
clock of its random half C. In each packet use its **actual** order
and match position i to i+d for a fixed positive stride d. These
pairs (x,y) must be fixed before the thinning. Call a pair bad if

    f(x) < t(y),    x loses at f,    y wins at t.

**Lemma.** Conditional on F, the expected number of bad pairs is
at most twice the conditional expectation of eⱼ.

For each x fix the highest key in F ∩ U(x), if any. Add just this
key to C, obtaining C' with clock s. Then t ≤ s ≤ f, s(x) = f(x),
and s(z) ≤ max(t(z),f(x)) everywhere. On a bad pair s(y) = t(y).
Every predecessor of x at f still precedes it at s. Every predecessor
of y at s already preceded it at t. Public tie breaks are fixed.
Thus x still loses and y still wins by diminishing returns. This
witness is a strict timestamp inversion.

Fix the resulting subset C'. Each pair has at most two preimages,
since only the coin fixed for that pair can differ. All witnessed
pairs at C' are vertex disjoint. Targets are distinct and donors are
distinct by the stride, and nobody both wins and loses at C'. Thus
every deletion cover pays at least one per distinct pair. Sum over
equiprobable subsets to prove the lemma. In particular we need no
single order witnessing all errors of the original thinning.

The factor two here is sharp. Use three labels 0,1,2 in true order,
with 0 and 1 parallel and 2 a coloop. Take empty R, reversed IDs,
packets (0) and (1,2), full F and stride one. The pair (1,2) is bad
whenever 2 survives. A strict inversion requires both 1 and 2 to
survive. Across eight outcomes the totals are four and two.

## A fixed stride without an extra logarithm

At step j use dⱼ = 2ʲ(L+h−j) with integer L ≥ 1. Each coarse winner
y outside the first dⱼ positions has a distinct target x. If any
of the dⱼ positions after x through y survives then

    f(x) ≤ w(x) < t(y).

Thus positive count increases summed over packets are at most p'dⱼ
plus the number of empty such windows plus the number of bad pairs.
An empty window has unconditional probability at most exp(−L−h+j).
We count all windows before testing who won. This uses no conditional
independence given F.

Summing over the steps costs at most

    2p'D(L+1) + 2n exp(−L) + 2 Σ E eⱼ.

Indeed Σ 2⁻ⁱ(L+i) = 2(L+1) for i ≥ 0. The increase from first to
last counts is bounded by the sum of positive increases. Cutting
at the true count would incur at most e₀ false positives by comparison
with the nearest prefix. Increasing the cut costs at most the increase.
Total false positives equal misses because the returned size is rank.

Choose L large, then A large and δ ∈ (0,1] small enough that
2(L+1)(Cδ+1/A) + 2 exp(−L) ≤ ε. Use the largest power of two D ≤ δB.
If δB < 1 use the full sample and return its exact basis directly,
since then B is bounded. This proves the stated costs.

## How different are the two hypotheses?

Take m disjoint parallel pairs (aᵢ,bᵢ), packets A and B by letter,
empty R and all A cheaper than all B. In a proxy the only B labels
that can win are in the initial run before the first sampled B.
Its expected size is at most 2ʲ. Hence E eⱼ ≤ 2·2ʲ by restoring
all A winners and all B losers. In contrast, for even m another
extension puts the first half of B first, then all A in index
order, then the remaining B. A alone requires m/2 corrections.
This comparison concerns the same two packets before refinement.
One may repeat the example in independent blocks of size Θ(B)
with packets already under the cap. It illustrates input dependence,
not a lower bound on other algorithms.

## Why not charge just the actual prefix error?

Keep exactly the same matroid and packets. Interleave the true
order as a₁,b₁,a₂,b₂,…,aₘ,bₘ. Again e₀ = 0. At sample rate
q = 1/D, write I and J for the last sampled indices through i
in A and B respectively, using zero if absent. They are independent
and identically distributed. Whenever I > J, bᵢ has the earlier
clock and wins its pair, irrespective of the public IDs. Thus

    Pr[bᵢ wins] ≥ (1 − Pr[I=J])/2,
    Pr[I=J] = (1−q)^(2i) + q(1−(1−q)^(2i))/(2−q).

For i ≥ D ≥ 2 the collision probability is at most exp(−2)+1/3,
so each such B wins with probability greater than 1/4. Returning
prefixes by the predicted counts misses exactly as many A labels
as the proxy awarded to B. For m ≥ 2D the expected misses exceed
m/8. Repeating disjoint copies keeps packet sizes within the cap
and the error linear even as D grows.

This defeats the single-sample count predictor using these packets
and empty R. The matroid itself is trivial. Comparing the two labels
in each pair first adds enough information to R that every proxy
gets all pairs right. The difference between the two examples is
the interleaving, invisible in the real winner bits even given both
within-packet orders.

## Verification

[PacketFlip.lean](../../LinearMatroid/PacketFlip.lean) proves restoration
from the clock inequalities, the greedy witness with public ties,
and the sum bound for edge-specific permutations of a finite coin
space given pointwise witness and cover bounds. The matching,
window estimates, sampling law and algorithmic composition are
written proofs. [The checker](../../scripts/check_packet_flip.py) exhausts each
chosen fine sample's thinnings on small binary instances, including
the sharp example. Run `python3 -B scripts/check_packet_flip.py`.
