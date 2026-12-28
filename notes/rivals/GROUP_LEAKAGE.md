# Few external threshold partners imply small cuts

[The sharp growth rate](LEAKAGE_RATE.md) for the ratio of maximum
group-cut connectivity to external threshold mass is Θ(4ᵈ/d^(3/2)).
Two groups in a binary matroid attain this within a factor of six.

Use independent uniform [0,1] priorities, **with no offsets**, on
any matroid. Define qᵢⱼ as in [the threshold graph](PIVOTAL_GRAPH.md).
Partition the ground set into groups of size at most d, d ≥ 1. Put

    Q = Σ_i Σ_{j outside i's group} qᵢⱼ,
    K = max_{A a union of groups} r(A) + r(E−A) − r(E).

**Theorem.** K ≤ 2·2ᵈ (2ᵈ⁻¹ + 1) Q. In particular for fixed d,
Q = o(n) permits prediction with o(n) missed winners on **every
input**, using comparisons only inside the groups. Use the padded
[local cut predictor](../cuts/LOCAL_CUT.md), sorting each group if necessary.
There is no prior on the real order. This includes, for example,
groups with several interchangeable partners and no dominant pair.

**Exact algorithm.** Put H = 1 + log* n. For fixed d the expected
comparison cost on every input is

    O_d(n + Q H log₂³(2H)).

Indeed the prediction has at most 2K wrong bits. Use [single-use
repair](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation) with
the [general solver](../general/FLOOD.md) on each minor, so L = O(H log₂²(2H)).
In particular Q = O(n/(H log₂³(2H))) suffices for linear comparisons,
without any condition on the minors. The partition can be chosen
by exhaustive search on the unweighted matroid. Each q is exactly
computable by enumerating permutations. No RAM bound is implied.

The issue is that moving a whole group past many others can be
very different from moving a single random label. We use a random
half-prefix as an intermediary and never need an estimate on the
effect of conditioning a long list of groups.

## Putting one group last in the prefix

Let B be the synthetic greedy basis and R the labels arriving by
time 1/2. For each group g, define

    L_g = |B ∩ R ∩ g| − [r(R) − r(R−g)] ≥ 0.

This counts lost winners if g's prefix members are moved to the
end of R in their original relative order. None can gain by moving
later. Write Q_g for the terms of Q with i in g. Then

    E L_g ≤ 2ᵈ⁻¹ Q_g.                                         (1)

Fix i in g arriving at s ≤ 1/2. Freeze its earlier group mates.
As we advance the outside prefix from s to 1/2, i can switch from
unspanned to spanned only once. For a switch at j arriving at u,
i and j must be parallel nonloops after contracting the earlier
group mates at s and all other outsiders before u.

Compared with the usual pivotal test at u, the only change in
distribution is that each other group mate enters with probability
s instead of u. For any pattern with a present and b absent the
probability ratio is

    (s/u)^a ((1−s)/(1−u))^b ≤ 2ᵈ⁻¹

for 0 < u ≤ 1/2. Integrate over 0 ≤ s ≤ u ≤ 1/2 and sum over i,j.
The integral in s contributes at most one and the integral of the
ordinary pivotal probability in u is bounded by qᵢⱼ. This proves (1).

## How much does a group's own draw affect its count?

Let k_g = |B ∩ g| and resample all priorities of g independently,
keeping outsiders fixed, to get k'_g. Then

    E |k_g − k'_g| ≤ Q_g.                                    (2)

Resample one i at a time. Conditional on all other priorities,
moving i from first to last can only add outside winners. An
outsider j changes status between those extremes exactly when i
and j are parallel nonloops at j's arrival with i omitted. That
event has probability qⱼᵢ = qᵢⱼ. The group count changes by at most
the number of changed outsiders since total basis size is fixed.
Every intermediate draw has the product law, so summation proves (2).

## A random union controls all unions

Retain a group only if entirely present in R, then thin independently
with probability 2^(|g|−d) of keeping it. The resulting union A
includes each group independently with probability ρ = 2^(−d).
Put pᵢ = Pr[i ∈ B] and f(X) = r(X) − p(X). Removing all unretained
groups from R decreases rank by at least the sum of their individual
rank drops by diminishing returns. Hence

    r(A) ≤ |B ∩ A| + Σ_g L_g.

The retention indicator I_g is independent of k'_g (resample only
that group), so E[I_g(k_g−p(g))] = E[I_g(k_g−k'_g)] ≤ Q_g.
Together with (1) this gives

    E f(A) ≤ (2ᵈ⁻¹ + 1) Q.

For any fixed union X, submodularity gives

    E f(A) ≥ ρ(1−ρ) [f(X) + f(E−X)].

To see this, replace sampling within each side by all-or-none
sampling, using independent coins for the two sides. Each replacement
can only decrease expectation. Fix the other side, enumerate the groups on this side,
and telescope the sampled increments. Each selected increment is
at least the increment with all preceding groups present. Taking
expectations gives the convex combination of the empty and full
choices with weights 1−ρ and ρ. Apply on both sides and use
f(∅)=f(E)=0. The bracket is precisely connectivity. Since ρ ≤ 1/2,
the claimed theorem follows.

The common support matters in (1) and in the chance of retaining
a whole group. With arbitrary calibrated offsets even q concentrated
on disjoint pairs can coexist with large cuts. For the nested pairs
in [calibration](CALIBRATED.md), put the first half of the pairs on
one side and the last half on the other. Their ranks are half the
total rank and the entire rank, respectively, for an even number
of pairs. All calibrated partners are internal. That setting needs
a prior-sensitive conclusion like [delayed pairs](PARTNER_PAIRS.md).


[GroupLeakage.lean](../../LinearMatroid/GroupLeakage.lean) proves the
simultaneous rank-drop inequality, the one-coordinate pattern
estimate and the submodular thinning lemma for rational probabilities.
The pivotal integration, resampling and assembly are written proofs.
