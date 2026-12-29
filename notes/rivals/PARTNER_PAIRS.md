# When synthetic partners predict the real answer

[Certain calibrated partners](CALIBRATED_BRIDGE.md) can hide arbitrary matroid optimisation on one designated label per pair. Every marginal is half, yet all comparisons outside the designated labels together reveal nothing about their answer.

Take **any matroid and any prior** on strict input orders. Let G be the
real minimum basis. Give each label an independent synthetic priority
Sᵢ = Uᵢ − yᵢ with Uᵢ uniform on [0,1]. Choose offsets so the synthetic
minimum basis B has the same inclusion probabilities p as G. See
[calibration](CALIBRATED.md) for existence, including boundary cases.

Pair up any disjoint labels with positive partner probability qᵢⱼ.
This is the chance that j supplies i's interior threshold. Write

    D = Σ_pairs (1 − qᵢⱼ),      m = number of unpaired labels,
    W = Σ_unpaired E[Tᵢ(1−Tᵢ)]/2 ≤ m/8,

where i wins synthetically iff Uᵢ < Tᵢ, up to null ties. Tᵢ depends
only on the other uniforms.

**Theorem.** With at most one real comparison per pair, fixed local
matroids on the pairs and singletons predict G with at most

    48 W + 144 D

expected wrong membership bits. Even the rule **take the cheaper
member of every pair** makes at most 96 W + 296 D expected mistakes
on paired labels. We make no feasibility claim for the prediction.
The bounds use only the marginals to choose the procedure. They hold
simultaneously for all priors with those marginals.

For example, if all labels are paired and D = o(n), comparing the
pairs learns the answer up to o(n) bits in expectation. Unpaired
labels of deterministic membership contribute nothing. A linear
matching of partners of probability 0.1 alone gives no useful bound.

## Delay each pair until both have arrived

For each group g (pair or singleton) give all members the time
Z_g = max_{i in g} Sᵢ. For real t, let R be the original synthetic
prefix through t and A the delayed prefix. Put f(X) = r(X) − p(X).
We claim

    E ∫ f(A) dt ≤ W + 3 D.                                    (1)

Fix a pair i,j and write ε = 1 − qᵢⱼ. Call the pair good at t if
both unit supports contain t and i,j are parallel nonloops after
contracting the other labels of R. The integral of its probability
of being good is qᵢⱼ. Indeed, condition on Sⱼ = t. Adding j to the
outside prefix must switch i from unspanned to spanned, exactly the
parallel nonloop test. The density on j's support is one. This also
proves symmetry. When this event holds at Sⱼ, B picks exactly the
earlier of i and j. If i is earlier it is still unspanned at its
arrival and spans j together with the outside prefix at Sⱼ. If j
is earlier the converse follows by monotonicity of span.

R loses just the early member of each partially present pair.
For a good partial pair that member is a coloop of R. All such
losses decrease rank simultaneously, by diminishing returns on
reinsertion. Since B fills R to rank,

    r(A) ≤ |B ∩ A| + number of bad partial pairs.

The supports overlap in length b ≥ qᵢⱼ > 0. A partial pair occurs
only in their union of length 2−b, so its integrated bad probability
is at most 2−b−qᵢⱼ ≤ 2ε. This step avoids charging for arbitrarily
large gaps between the offsets of different pairs.

It remains to integrate E[|B ∩ A| − p(A)]. For a group with count
k = |B ∩ g| its contribution is

    E[(E Z_g − Z_g) k].

Indeed integrate from below every support to above every support
and cancel the upper endpoint using E k = p(g). For a singleton,
conditioning on Tᵢ gives E ∫₀^Tᵢ (1/2−u) du, exactly its term in W.
For a pair replace k by k−1 in the centred product. Its absolute
value is at most 1[k ≠ 1] since the maximum ranges over an interval
of length one. The event at Sⱼ above bounds its expectation by ε.
This proves (1).

## Give the blocks independent signs

For a time vector v constant on each group, write

    J(v) = p·v − min_basis H v(H) = ∫ f({i : vᵢ ≤ t}) dt.

Greedy fills every prefix, proving the identity. J is convex as a
maximum of linear functions. Each Z_g has density at most two by
the union bound, and the groups are independent. Split each time
at its median. The two conditional means are c_g ± d_g with
c_g = E Z_g and d_g ≥ 1/8. Indeed on either side the conditional
density is at most four, so the mean distance from the median is
at least ∫₀^(1/4) (1−4s) ds = 1/8.

Independently keep each median bit with probability 1/(8d_g),
otherwise replacing it by a fresh fair bit. Given the resulting
independent signs σ the conditional mean vector is c + σ/8.
Jensen and (1) give

    E_σ J(c + σ/8) ≤ W + 3 D.                                  (2)

Only an **average** over signs is needed. In particular there is
no claim about the worst ordering of the groups.

## From signs to real comparisons

At time t let L contain groups already past both possible times
and F the groups between their two times, using half-open intervals.
The signed prefix is L plus a uniformly random union U of groups
in F. Apply the [one-height argument](../channels/SCORE_WINDOWS.md#solve-at-one-height)
to (M/L)|F. Here are the constants. Stably processing L, then F,
then the rest costs at most 2f(L)+2f(L∪F) expected wrong bits.
The [local cut](../cuts/LOCAL_CUT.md) costs at most 3K more, with K the
maximum connectivity of a union of active groups in this minor.
The symmetric-difference argument gives K ≤ 2 E λ(U), and

    E λ(U) = 2 E f(L ∪ U) − f(L) − f(L ∪ F).

Thus the expected active errors are at most 12 E f(L ∪ U).
Integrate and use a uniform random translate of a grid of spacing
1/4. Every group is active exactly once. By (2) this costs at most
48(W+3D) bits. The bound at each height depends only on p, so a
grid with at most the mean integrated charge can be fixed using p
alone. Each resulting local minor needs at most one comparison.

A two-label matroid either takes the cheaper member or has a fixed
answer. Each paired marginal differs from 1/2 by at most 2ε. The
support shift is at most ε so the earlier-label probability differs
from 1/2 by at most ε, and the synthetic rule disagrees with that
choice with probability at most ε. A fixed answer therefore costs
at least 1−4ε expected bits on this pair. Replacing it by the cheaper
member costs at most two bits, hence at most twice the former cost
plus 8ε. Summation gives the second bound.

## Consequence for the general problem

On the [hard sequence](CALIBRATED.md#consequence-for-hard-priors),
let p' be the posterior after comparing the pairs. Then
Σ E(p'ᵢ−pᵢ)² = o(n) by the threshold energy bound and Jensen.
Each paired bit starts with variance at least 1/4−ε. Its expected
posterior variance is bounded by its prediction error. With P pairs,
total variance and the first bound therefore give

    P/2 ≤ 48 W + 146 D + o(n).

So a hypothetical hard sequence cannot be nearly covered by nearly
certain partners. The restriction also applies to a smaller matching
if the other labels have little W. The remaining problem is to
exploit partners of moderate probability or deal with diffuse rows.
This is a necessary condition on hard priors, not a worst-case
linear algorithm.

[PartnerPairs.lean](../../LinearMatroid/PartnerPairs.lean) proves the
simultaneous coloop charge from the rank axioms, the centred count
bound and numerical steps including the variance implication.
[ScoreWindows.lean](../../LinearMatroid/ScoreWindows.lean) has the cut
inequality and active error accounting. The probabilistic arguments,
including calibration, conditioning and integration, remain written
proofs.
