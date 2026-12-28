# A single comparison as a test of a prior

**Update.** [Affine orders](AFFINE_ORDER.md) give diffuse binary
examples where every single comparison has vanishing gain.

The [posterior reduction](POSTERIOR.md) asks for an experiment with a
positive constant rate of squared movement in membership probabilities.
Here are sufficient conditions using **one comparison**. They work for
every matroid and every distribution on strict orders. They do not yet
establish a constant rate for every diffuse prior.

Fix a pivot y, write L for its random set of cheaper predecessors and
G for the optimum. Use pₓ = Pr[x ∈ G], f(S) = r(S) − p(S) and

    s = E f(L),       tₓ = Pr[x < y],       vₓ = tₓ(1−tₓ).

Set tᵧ = 0. All these numbers refer to the prior. The algorithm need
never find L. Let M be the largest expected posterior gain from one
comparison incident with y, taking zero if all are certain.

## A lower and upper bound for the same slack

For **every** pivot,

    pᵧ(1−pᵧ) ≤ s ≤ ∑ₓ min(vₓ, √(M vₓ)).                       (1)

In particular, for any set A of potential partners,

    M ≥ (max(0, s − ∑_{x outside A} vₓ) / ∑_{x in A} √vₓ)²       (2)

when the denominator is positive. Thus a diffuse pivot with a bounded
number of uncertain partners and a sufficiently small tail suffices.
One can also substitute any lower bound on s. The right side of (1)
is monotone in M, so using it directly avoids choosing A.

**Proof.** The prefix rank identities give

    f(L + y) = f(L) + 1[y ∈ G] − pᵧ.

When y loses, f(L) ≥ pᵧ. Otherwise f(L) ≥ 0. This gives the lower
bound and also shows that including the pivot leaves expected slack
unchanged. For the upper bound use r(L) = |G ∩ L| to get the exact
identity

    s = ∑ₓ Cov(1[x < y], 1[x ∈ G]).

The individual covariances can have either sign. For a comparison of
probability t let a,b be the two conditional probabilities that x wins.
Its covariance with that membership bit is t(1−t)(a−b). Its expected
squared change in that coordinate alone is t(1−t)(a−b)². Thus the
covariance has magnitude at most both vₓ and √(M vₓ), with zero for a
certain comparison. Summation proves (1). For (2) use the first cap
outside A and the second inside. No independence has been assumed.
The comparison attaining the largest gain can be found by free search
over the prior.

For example if pᵧ = 1/2 and ∑ outside A vₓ ≤ 1/8 with |A| = d ≥ 1,
we have M ≥ 1/(16 d²). This remains true with arbitrarily many tiny
probabilities outside A, even if their square roots have unbounded sum.
For a concrete prior take disjoint pairs with y and its partner first
in a fair orientation. With probability 1/(16n) move their whole pair
to the end. Use A consisting of the partner. The remaining n−2 labels
contribute less than 1/16 in total variance but Θ(√n) in square roots.

## A stronger lower bound from pairwise probabilities alone

Write t(B) for the sum of the tₓ over a basis B and t·p for their
p-weighted sum. Then

    s ≥ max_B [ t(B) − t·p + (1−pᵧ) 1[y ∈ B] ].               (3)

Indeed r(L) ≥ |B ∩ L|, and applying the same inequality to L + y gains
1−pᵧ when B includes y. Maximise by ordinary greedy on the known scores
tₓ with the pivot score changed to 1−pᵧ. This requires no comparison
of the unknown weights. Averaging the expression over an independent
draw of B from the optimum law recovers pᵧ(1−pᵧ).

A simple example shows why the maximisation can matter. Take a uniform
matroid on 4m+1 labels and split 4m labels other than y into equal blocks H and K, with
rank 2m. With equal probability put H first or K first. When H is
first insert y just after it. When K is first put y last. Then
pᵧ = 0, all other marginals are 1/2, t is 1 on H and 1/2 on K.
Choosing B = H gives s ≥ m/2. Formula (2) gives M ≥ 1/4.
Even a pivot whose own membership is certain can be informative.

## Implications and limitations

If the linear conjecture fails, [the reduction](POSTERIOR.md) gives
diffuse priors on which M tends to zero uniformly over all pivots.
On those priors, for each pivot the full slack, hence also the
optimisation gap in (3), must be covered by the capped sum in (1)
with a vanishing M. In particular every pivot with marginal bounded
away from 0 and 1 must have a nonvanishing tail of comparison variance
outside **every** bounded list of partners.

This is only a necessary condition. Even independent fair pairs in
uniform random block order have s = 1/4 and all other tₓ = 1/2.
The slack bound then gives only order 1/n² for M while comparing
partners gains 1/2. Unrelated blocks inflate the denominator. If the
matroid is a direct sum, (1) can be applied inside each component
using the marginal law of its internal order. Correlation with other
components can only add to the gain.

[PivotGain.lean](../../LinearMatroid/PivotGain.lean) checks the covariance
and variance algebra, rare-event bound, predecessor inequality,
finite sum and witness extraction and combination of the two basis
bounds. The probability and greedy interpretations are written arguments.

[Localising the comparison](LOCAL_SIGNAL.md) removes unrelated labels
by charging the expected rank shortfall after outside winners are fixed.

[An expensive pivot](HIDDEN_PIVOT.md) shows why the experiment needs
to choose where to learn, even on a simple graph with two trees.
