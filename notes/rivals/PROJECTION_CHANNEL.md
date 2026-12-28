# Guess the projected matroid, allowing correlated exterior winners

The [one-sided split](CONTEXT_TRANSFER.md) has a limitation. Even
when each outside membership probability is accurate, independent
coins can give a badly biased rank. We can instead sample correlated
choices. The information cost can be measured **after** those
choices have been converted to a matroid on the inside labels.
This can discard a linear number of irrelevant bits.

## An example where the rank bias alone is linear

Use 2m coordinate directions uᵢ,vᵢ over the reals. For each i
put two copies of uᵢ and one of vᵢ on side B. On A put one more
copy of each uᵢ and a pool of 2m generic vectors. Choose the pool
so that any 2m distinct coordinate directions and pool members
in combination are independent (the finitely many required
determinants are nonzero polynomials).

In each triple independently take one label, with probabilities
1/4,1/4,1/2 respectively. Call the result Z. Independently choose
a uniform m-subset Y of the pool. The order starts with Z and Y
in any interleaving, followed by everything else. The basis is
exactly Y ∪ Z. There are 2^m equally likely projections onto A,
distinguished by which copies on A become loops.

Contracting an independent bit sample with the correct marginals
uses in expectation only

    m (1 − (3/4)² + 1/2) = 15m/16

dimensions. The pool spans, so the expected local answer size
is 17m/16. This forces at least m/16 expected errors regardless
of the solver. In contrast, a **fresh choice of one per triple**
gives exactly Y for every input in the support. All Y labels come
first on A and remain a basis after any such contraction. Solving
on B with Y contracted then gives Z. Neither solve needs to know
the order within the winners. One can implement both by selecting
the first m in each part on this promise, verifying the combined
answer and sorting on failure for correctness off support.

## The bound

Let P(X) be the matroid on A after contracting X ⊆ B and deleting
B − X. Write F(π,P) for its greedy answer in internal order π.
Use the distance

    d(P,Q) = max_π |F(π,P) △ F(π,Q)|.

This is computable for free. It distinguishes different ranks on
any subset by putting that subset first. Let S = P(Z) for the real
exterior winners. Then F(π,S) = Y. Use any fixed reference law ν
on projections. Assume for every 1-Lipschitz function f under d,

    ln E_ν exp(t(f − E_ν f)) ≤ t² V/8     for real t.             (1)

For the algorithm, draw P independently from ν and solve on A.
As before use that answer to choose the second minor on B.

For analysis one may couple a surrogate Q to G = (Y,Z) by any
random channel using only G and fresh randomness. Define

    a = E d(S,Q),
    D = KL(law(Q) || ν) + I(Q ; Y).

Information here is in nats. A hidden message C together with Y
specifies a set of orders containing the true π. Let e be the
expected maximum error relative to Y over those orders on S.
There is no restriction on how C is obtained, and the algorithm
never sees it. With l = I(Q ; C | Y),

    E |F(π,P) △ Y| ≤ e + a + √(V (D + l)/2).                 (2)

The two-part error is at most twice this. One can always take Q=S.
If ν is the actual law of S then only I(S ; Y,C) remains inside
the square root. In particular one need not pay I(Z ; Y) for
correlations invisible in the projection.

**Proof.** For fixed Y,C use the function

    f(P) = max_{σ described by Y,C} |F(σ,P) △ Y|.

Each term is 1-Lipschitz, hence so is their maximum. The left side
of (2) is bounded by the mean of E_ν f. Under μ = law(Q | Y,C)
we have E_ν f ≤ E_μ f + √(V KL(μ || ν)/2). Indeed apply Jensen
to exp(−t(f − E_ν f)) divided by the likelihood ratio under μ,
then minimise KL/t + tV/8 over t > 0. Average over Y,C. The mean
of E_μ f is at most e+a by the triangle inequality. The mean
divergence is D+l by the chain rule. Use concavity of square root.
Zero variance follows by continuity. Infinite divergence gives
no claim. This proof also works for any matroids on A as guesses.

## Computing a variance budget from the unweighted matroid

Generate the reference projection by independent random seeds.
If changing seed i can move the projection by at most cᵢ in d,
take V = Σ cᵢ². Reveal the seeds successively. Given the past,
the conditional means after the next reveal have range at most
cᵢ by coupling all later seeds identically. The log moment bound
for a centred variable of range c is t²c²/8, by integrating the
variance bound c²/4 under exponential tilts twice. Iterate.

In particular a seed may specify **any subset of a whole group**
Dᵢ of outside labels. Hold the other choices fixed. If L and U
are lower and upper sets sandwiching every possible contraction
for this reveal, then every answer lies between the winners
with U contracted and the winners with L contracted, by diminishing
returns. Their difference in size is

    r(L ∪ A) − r(L) − r(U ∪ A) + r(U).                        (3)

Take the maximum over the other choices for a valid cᵢ. With
U = L ∪ Dᵢ and L disjoint from Dᵢ this is at most

    λ(Dᵢ) = r(Dᵢ) + r(E − Dᵢ) − r(E),

since the marginal of Dᵢ at L is at most r(Dᵢ) and at L ∪ A is
at least r(E) − r(E − Dᵢ). Thus bounded groups suffice for V=O(n),
as do arbitrary disjoint groups with Σ λ(Dᵢ)² = O(n). Alternatively
a seed changing at most k bits costs cᵢ ≤ k by
[Hamming sensitivity](../../LinearMatroid/ContextTransfer.lean).

Another example is taking the exterior part of a synthetic greedy
basis with independent priorities. Resampling one key changes at
most two memberships, giving V ≤ 4n. Indeed the set of other
winners can only shrink as that key moves earlier, and the basis
size is fixed. The priority laws need not model the real keys.

## Which cuts now force incompatible orders?

[Predictable bits](PREDICTIVE_CUT.md) give a further test even when
both marginal histograms and entropy densities are identical.

On the [hard sequence](HARD_SPLITS.md) consider a fixed cut with
either of these discrepancies of order Ω(n), where h=H(G)/n:

* a marginal histogram discrepancy as in that note, or
* the absolute difference between H(Y) and h times the size of A.

If the first prediction had o(n) errors, the sequential argument
below would rule out each discrepancy. Thus it has Ω(n) mean
error. Suppose V = O(n), D = o(n) and a = o(n). Then **every**
certificate with e = o(n) has l = Ω(n), even if G has a linear
entropy deficit from independent membership bits.

The [incompatible order array](CONTEXT_TRANSFER.md#stronger-packing-with-actual-orders)
also follows with **actual exterior columns** and any common
cheap transcript T. Here are the details for a noisy surrogate.
For a fixed row (π,Y) the independent loss is 1-Lipschitz in P.
By the mean error bound, on a positive mass of rows its ν-mean is
at least 3αn for some fixed α > 0. By (1) its chance of loss below
2αn is at most exp(−βn) for some β > 0, using Chernoff's inequality.
Discard draws with d(S,Q) > αn, losing o(1) mass. The mean log
density of Q given Y,T relative to ν is

    D + I(Q ; T | Y) ≤ D + I(G ; T) = o(n),

by the channel restriction. Its negative part has mean at most one,
so discard draws with log density above βn/2 at cost o(1) mass.
For a positive fraction of (Y,T) the remaining good mass is bounded
below by a constant. Draw exp(βn/5) independent good realisations at
one such (Y,T), rounding down. For any off-diagonal row i and column
j, Qⱼ has density at most a constant times exp(βn/2) relative to ν.
The probability that Sⱼ gives error below αn in row i is therefore
O(exp(−βn/2)). Union bound. The diagonal is correct on Sᵢ, and
every wrong column uses an actual set Zⱼ, regardless of the model.

### A case with equal marginals

Suppose the labels are partitioned into bounded groups, and the
sum of group entropies minus H(G) is o(n). Take a cut respecting
the groups. On B sample each group's winner pattern independently
from its own marginal, then project. Here V = O(n). With Q = S
we have a = 0 and, by data processing,

    D ≤ Σ_{groups in B} H(group) − H(Z | Y)
      ≤ Σ_{all groups} H(group) − H(G) = o(n).

For example let half the labels be singletons with fair membership
bits and the other half be pairs with exactly one fair winner.
Allow o(n) total entropy loss across groups, as when the singleton
winners are conditioned to have exactly half the available slots.
All marginals are identical. Yet h approaches 3/4 bit per label,
versus 1 on the first side and 1/2 on the second. A hard sequence
of this type must admit the incompatible arrays in **both**
directions. Its deficit from individual independent bits is about
n/4, so the earlier sublinear-deficit argument does not apply.
This example illustrates the necessary condition, with no claim
that a hard sequence exists.

## Why sequential solves are allowed

Here the first matroid is determined by independent coins T₀ and
the second by T₀ and the first local answer U. Denote the second
answer by W. The partition itself is fixed. Apply the
[record calculation](HARD_SPLITS.md#the-potential-calculation)
to the first task given T₀, then to the second given T₀,U.
The solver can ignore the earlier comparisons. Each conditional
problem has its matroid fixed before its own comparisons, so the
record bound applies. The conditional ranks sum to |U|+|W|
pointwise. Pre-solve marginals still average to the respective
predicted marginals by the tower rule. The two entropy terms sum to

    H(U | T₀) + H(W | T₀,U) = H(U,W | T₀).

Thus all drift and dispersion estimates hold. In particular
H(U | T₀) = h|A| + o(n) when entropy is measured in the same units
as h. If the error is o(n), coding its mask changes this to
H(Y) = h|A| + o(n). To get the analogous conclusion for Z one
cannot simply reorder the calls. Here H(Z | Y) = h|B| + o(n)
follows directly. If the reverse
prediction also has o(n) error, running the reverse experiment gives
H(Z) = h|B| + o(n) as well and therefore I(Y ; Z) = o(n).
Consequently linear mutual information obstructs at least one
direction, without specifying which one.

[ProjectionChannel.lean](../../LinearMatroid/ProjectionChannel.lean)
checks the diameter and connectivity bounds from rank axioms.
The information and record calculations are written proofs.
