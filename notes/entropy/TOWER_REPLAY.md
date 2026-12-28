# Sparse samples still agree after adversarial erasure

[Hidden tiers](HIDDEN_TIERS.md) handles adversarial moves, erased samples and unknown per-label rates.

[Group replay](GROUP_REPLAY.md) allows very sparse samples.
[Robust replay](ROBUST_REPLAY.md) allows a constant fraction of a
fixed-density sample to be erased. We can have both, with a single
erasure constant independent of density. The key is to charge for
the entire suffix exposed by erasing the latest proxies.

## Statement

Suppose expected linear comparisons fail. Use the original
[record priors](../rivals/HARD_SPLITS.md) of diverging rate R.
Write n for the number of labels and L for the per-label bound
in [group replay](GROUP_REPLAY.md). Choose an integer a with
L(a) = o(R), for example a tower of twos of height floor(√R).
The [general bound](../general/FLOOD.md) implies this example is
n^o(1). Take two uniform disjoint samples A,B of size t with
2t ≤ n and d = n/t = o(a). In particular t = ceil(n/√a) works.

After any preparation P costing o(nR) expected comparisons, draw
the masks independently of the order and P. From each sample erase
at most δt labels in expectation. Give a proposed permutation of
the remaining labels missing at most 2^(cRd) true members at any
prefix length. For absolute δ,c > 0 sufficiently small, the two
resulting lists U,V satisfy

    I(U ; V | P,A,B) ≥ c nR.

All logs are binary. The adversary can coordinate both changes
after seeing everything. This is a necessary condition on hard
priors. We have no contradiction to it yet.

## Paying for small groups

Allow a prior on the same matroid with deficit Δ = RW − D as in
[blind replay](BLIND_REPLAY.md). Run a growing sorted chain experiment
T after P, with total expected comparison cost C including P.
Each query compares a target with a current pivot. Insert only at
a determined gap. Answers between pivots are free. Include the
independent experimental tape in P. Form the hidden expiry groups
at the true minimum basis G as in [group replay](GROUP_REPLAY.md).
Let q be the final pivot count and M the number of labels in groups
of size at most a.

For 0 < η ≤ 1, put F = C + O(n/η) + Δ. Then

    E q ≤ ηn + F/R,          E M ≤ 140ηn + 8F/R.

The first bound follows from [chain sandwich](CHAIN_SANDWICH.md)
and the [price per decision](DECISION_PRICE.md), adding Δ to the
bill for a near-record. For the second, run the [expiry probes](../prices/EXPIRY.md)
at accuracy η. These extra comparisons are for the bound only.
Maximise the following variant of the [row score](../certificates/ROW_BLOCKS.md)
over both polarities, all bases, w retained rows and h suspended
columns, requiring remaining components of size at most a.

    z = w − 35h − v/4

Here v counts labels in components containing a retained row.
The true basis, oriented to have at least M/2 rows in small groups,
witnesses z ≥ M/4 − 35ηn. Keep those rows except exceptional ones
and suspend exceptional columns. All surviving incident edges stay
inside their groups, so v ≤ M. The two kinds of exceptions total
at most ηn.

On the maximiser solve just the components counted in v. Isolated
columns contribute no winners. Let ℓ = O(L(a)) ≤ R/8 bound the cost
per local label. Restore the h columns to the w local winners.
As in the row reduction the reversed dual core has rank h and every
rejection in that polarity certifies an original working-polarity
winner. Solve its independent 1/18 sample at expected cost at most
9R E(w+h)/18 by the ceiling bound. Filter to at most 18 E h expected
survivors. Pricing these decisions gives

    R E(w − 35h) ≤ 2(F + ℓ E v).

The volume penalty absorbs the local solves. Applying the witness
inequality gives the stated bound on M.

## The suffix exposed by erasures

Condition on the order and experiment, which never use the masks.
For one uniform sample take p = t/(2n). Couple it to an independent
Bernoulli-p subset by taking the first t and first K labels of the
same uniform permutation, K independently binomial with parameters
n,p. The Bernoulli choices are independent across labels. The two
sets are coupled, and Pr(K > t) ≤ 2/t by the variance bound.

In a group of size m read the Bernoulli bits from latest to earliest.
For H(j) hits among the first j bits put

    X = max over 0 ≤ j ≤ m of (pj − 2H(j)).

**Lemma.** E X ≤ 2 uniformly in p and m. Appending a bit cannot
decrease the peak, so its second moment cannot decrease. Prepending
an independent bit B gives the same new law, with peak
max(0,X+p−2B). Its expected squared increase conditional on X is
at most −2pX + 4p − 3p² by dropping the truncation before squaring.
Averaging proves the claim.

On K ≤ t, let j be the number of labels strictly after the latest
surviving sample member, or m if none survives. Every Bernoulli hit
in this suffix was erased. Thus pj ≤ X + 2e where e counts erasures
in this group. This holds simultaneously for every erasure choice.
Summing over groups larger than a and paying n on coupling failure,
the expected total uncovered length J satisfies

    E J/n ≤ 4d/a + 4 E(total erasures)/t + 2/t.

In particular losing a constant fraction of the sample costs only
a constant fraction of the ground set, even if the adversary targets
the longest gaps.

## Replay and shared information

Use the [posterior gap experiment](GROUP_REPLAY.md#one-visit) with
b = floor(τR) comparisons per target and m = b−5 bits of surprise
per nonpivot, for a small fixed τ. Take η = 1/√R. Then

    E q/n ≤ τ + o(1),    E M/n ≤ 8τ + o(1),
    H(T | P,A,B) = H(T | P) ≥ (b−5)(n−E q).

To correct a proposed order with prefix error u, send the signed
displacement of each survivor. Total absolute displacement equals
the sum of symmetric differences of corresponding prefixes, at most
2ut. A sign and a gamma code for one plus the magnitude cost
O(t(1+log(1+u))) bits in total by concavity.

Given the corrected list, send G, the forest degrees identifying the
groups, a mask of the M+J exceptions, the pivot insertion shape and
the sample-pivot merge in O(n) bits. Send each exceptional target's
answers literally in b bits, padding unused bits. For every other
target x use the latest surviving member y of its group. For final
pivot slots p and expiry dates s we have

    lo(x) ≤ p(x) ≤ p(y) ≤ s(y) = s(x) ≤ hi(x).

Thus y replays every comparison of x before insertion. Count each
sample copy before its own pivot copy on ties. The shape supplies
final pivot indices during decoding, as in [coarse replay](COARSE_REPLAY.md).
The expected message bounds H(T | P,A,B,U) by

    O(n) + b n (8τ + 4δ + o(1)) + O(c nR).

The same holds for V. Subtract both bounds from H(T | P,A,B) to
lower bound the claimed mutual information by the chain rule.
Choose τ and δ small first, then c small compared with τ.

## A smaller budget and no basis at the decoder

For a fixed observation channel Y giving one such sample mask and
list, independent of experiment coins conditional on the input,
choose the [tilted prior](BLIND_REPLAY.md) for this channel. It has
Δ ≤ n√R and I(G ; P,T | Y) ≤ C/√R. Take C = o(n√R), b = o(√R),
d tending to infinity, b d/a = o(1), b/t = o(1), expected erasures
o(t/b) and log(1+u) = o(d). Then **H(T | P,Y) = o(n)** for every
such chain experiment with at most b queries per target. For example
use b = floor(R^(1/3)), t = ceil(n/√a) for the tower above, at most
t/√R erasures and u = floor(2^√d).

Indeed b E(M+J) = o(n) and E q = o(n). Encode the exception mask
by its size and subset index. This costs o(n) in expectation by
concavity. Shape, merge and displacements also cost o(n). Given G
we can compress the remaining forest degrees as follows.

For each fixed k only o(n) vertices in expectation have internal
group degree at most k. Outside the ηn exceptions such vertices
have at most k unverified neighbours after removing exceptions.
Apply [the uniform degree bound](DECISION_PRICE.md) (3) after expiry
probes with Δ added to the bill. Choose landmarks independently at
rate 1/√k and add all undominated vertices. The expected count is
at most n/√k + n exp(−√k) + o(n). Connect the landmarks within each
group by assigning every other vertex to an adjacent landmark and
spanning the resulting connected quotient. Each quotient edge needs
at most two extra landmarks. Taking minimum size and then letting
k grow gives o(n) expected landmarks.

Span these landmarks in each group and attach everyone else as
leaves. Send the landmark mask and their degrees, which sum to at
most 2n. For r landmarks the subset index and stars-and-bars code
cost O(log n + r log(2+n/r)) bits, hence o(n) in expectation.
All other degrees are one. The [forest decoder](../../LinearMatroid/SealForest.lean)
recovers the groups without their order. This proves H(T | P,Y,G)
= o(n). The tilt inequality removes G.

[SuffixLoss.lean](../../LinearMatroid/SuffixLoss.lean) checks the
pathwise prefix inequality, the Bernoulli expectation bound for
rational p, and the scalar cancellation in the row score. The
coupling, matroid reductions and information arguments are written proofs.
