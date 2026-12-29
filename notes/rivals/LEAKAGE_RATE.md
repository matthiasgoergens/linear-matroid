# The exponential cost of missing interactions

[Partial groups](PARTIAL_LEAKAGE.md) let us predict on just the small groups with few external threshold partners. The error exponent 1/d for group size d is sharp when the remaining labels are unrestricted.

[Merging competing packets](PACKET_RIVALS.md) uses sampled
contractions to discover small groups, with an O(d³) approximation
to the best maximum connectivity of unions of groups of size at most d.

[Uniform random prefixes](UNIFORM_WINDOW.md) can hide an arbitrary
optimisation instance. Even with exactly calibrated zero shifts,
the synthetic partner laws on all shallow minors can be exponentially
close to those for ordinary selection.

For any partition into groups of size at most d, let Q be the sum
of the **directed** probabilities qᵢⱼ across groups under a uniform
random permutation. Let K be the maximum connectivity of a union
of groups, as in [the half-prefix proof](GROUP_LEAKAGE.md). Write
C = binom(2d,d).

**Theorem.** For every d ≥ 1,

    C/(4d) ≤ sup K/Q ≤ 3C/(2d),

taking the supremum over all matroids and partitions with Q > 0.
The upper inequality K ≤ 3CQ/(2d) also holds at Q = 0. Thus the
correct growth is Θ(4ᵈ/d^(3/2)). In particular the exponential
dependence cannot be removed by sharpening the half-prefix analysis.

## The rare interaction

Take two groups A and B of d elements each, with rank function

    r(S) = min(d, min(1, |S ∩ A|) + |S ∩ B|).

This is a truncation of a partition matroid. It is even binary.
Use the d unit vectors for B and d copies of their sum for A.
The cut has connectivity one. For i in A and j in B, after
contracting a prefix omitting both, they are parallel nonloops
exactly when **all** remaining B and **none** of the remaining A
have arrived. Thus

    qᵢⱼ = ∫₀¹ u^(d−1)(1−u)^(d−1) du = 2/(d C),
    Q = 2d² qᵢⱼ = 4d/C.

This obstruction persists for direct sums of any number of copies.
It concerns a particular structural estimate. Optimising this example
itself is easy. Compare the minimum of A to the maximum of B and
replace that maximum if the minimum is cheaper.

## Vary the prefix instead of fixing it halfway

Use d ≥ 2. For d = 1 each nonloop, noncoloop has exactly one
threshold partner per permutation of the other labels. Thus Q counts
those labels and K ≤ Q/2 since either side bounds connectivity by
its number of such labels.

Run synthetic greedy on independent uniforms and call its basis B.
Let R be the prefix through t, where 0 < t < 1. Write

    L_g(t) = |B ∩ R ∩ g| − r(R) + r(R−g),
    L(t) = Σ_g E L_g(t).

Fix a cut X,Y of whole groups. On each side separately retain only
groups entirely present in R, thinning independently with probability
t^(d−|g|) of keeping a complete group. Write A_X and A_Y for these
unions. Each group has retention probability t^d. Intersecting A_X
with a fixed basis of X gives E r(A_X) ≥ t^d r(X), and likewise
for Y. By simultaneous rank drops as in the half-prefix proof,

    r(A_X) ≤ |B ∩ A_X| + Σ_g L_g(t),

and the same for A_Y. Each side pays for all groups, but the two
retained counts together include each group at most once.

For k_g = |B ∩ g| and I_g the retention indicator, resample g one
label at a time to obtain k'_g independent of I_g. At the step for
i, any change of an outside winner j requires the pivotal event
with i omitted. That event uses a product draw on the other labels,
independent of the original uniform of i, even though some group
mates have already been resampled. Retention requires that original
uniform to be ≤ t. Therefore

    E[I_g(k_g − k'_g)] ≤ t Σ_{i in g, j outside g} qᵢⱼ.

Indeed a change in the count is bounded by the number of changed
outsiders. Sum over both sides, using Σ E[I_g k'_g] = t^d r(E).
Taking a maximising cut gives

    t^d K ≤ 2 L(t) + t Q.                                    (1)

## Integrate away the change of distribution

For i,j in distinct groups let hᵢⱼ(u) be their pivotal probability
when the other labels enter independently with probability u.
Its integral is qᵢⱼ. A winner i arriving at s ≤ t can lose when
its group is moved last in R only via a switch at an outsider j
arriving at s ≤ u ≤ t. At the switch, group mates of i use cutoff
s and the remaining labels use u. The likelihood ratio for every
pattern is bounded by ((1−s)/(1−u))^(d−1), since a present mate
contributes s/u ≤ 1. Hence

    L(t) ≤ Σ_external ∫₀ᵗ hᵢⱼ(u) ∫₀ᵘ ((1−s)/(1−u))^(d−1) ds du.

Multiply by (1−t)^(d−2) and integrate from zero to one. In the
order u first, the two remaining integrals have product

    [∫₀ᵘ (1−s)^(d−1) ds] [∫ᵤ¹ (1−t)^(d−2) dt] / (1−u)^(d−1)
    = [1−(1−u)^d] / [d(d−1)] ≤ 1/[d(d−1)].

Consequently with weight w(t) = d(d−1)(1−t)^(d−2) we have

    ∫ w L ≤ Q,     ∫ w t = 1,     ∫ w t^d = 2d/C.

The last equality is the integer beta integral. Integrating (1)
now yields (2d/C) K ≤ 3Q.

## Scope and checks

[LeakageRate.lean](../../LinearMatroid/LeakageRate.lean) proves the
pattern likelihood inequality by induction, the cut and pivotal
tests for the example, and numerical implications. The rank-drop
lemma is in [GroupLeakage.lean](../../LinearMatroid/GroupLeakage.lean).
The random experiment, integration and representation argument
remain written proofs. [Exact checks](../../scripts/check_leakage_rate.py)
enumerate contracted subsets and group cuts for the example through
d = 7 and 500 seeded binary instances. They test the formulas,
not sharpness of the constant. Is the two-group example extremal?
