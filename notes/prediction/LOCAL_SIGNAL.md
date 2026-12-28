# Localising a pivot comparison by contracting the outside winners

The [pivot bound](PIVOT_GAIN.md) can be diluted by unrelated labels.
Here we can choose **any** neighbourhood A containing the pivot y,
even in a connected matroid. We pay for a possible mismatch between
the marginal probabilities and the rank constraints inside A.

Use the prior on orders from [the posterior reduction](POSTERIOR.md).
Let G be the true minimum basis, p the vector of membership probabilities,
L the predecessors of y, and tₓ = Pr[x ∈ L]. For analysis only put

    F = G − A,      ρ(X) = r(F ∪ X) − |F|     for X ⊆ A.

So ρ is the random rank function after contracting the outside winners
and deleting the outside losers. Define

    D(A) = E max_{X ⊆ A} [p(X) − ρ(X)].

This depends only on the distribution of optimum bases. The maximising
set may depend on F. The experiment never has to learn F.

**Theorem.** Put vₓ = tₓ(1−tₓ). Let M be the greatest expected squared
posterior movement from one comparison of y to a member of A − y, or
zero if there are no such comparisons. Then

    pᵧ(1−pᵧ) − D(A)
       ≤ ∑_{x ∈ A} Cov(1[x < y], 1[x ∈ G])
       ≤ ∑_{x ∈ A} min(vₓ, √(M vₓ)).

In particular a bounded neighbourhood in which the left side is bounded
below by any positive constant gives a constant learning rate. If the
general linear bound fails, there must be diffuse priors with

    D(A) ≥ max_{y ∈ A} pᵧ(1−pᵧ) − o(1)

uniformly on bounded sets. This requirement concerns only the law of G.

## Proof

For every global prefix P, the local prefix X = A ∩ P satisfies
ρ(X) = |G ∩ X|. Indeed F together with the local winners in P is
independent. In the other direction, rank submodularity gives

    r(F ∪ X) ≤ r(F ∪ P) ≤ |F| + r(P) − |F ∩ P|,

and G fills P to rank. This equality holds for every realisation.

Write d for the realised maximum in D(A), and put X = A ∩ L.
If y wins, |G ∩ X| ≥ p(X) − d. If y loses, apply the same argument
to X + y, gaining an extra pᵧ on the right. Taking expectations gives
the lower bound. The individual covariance bounds are exactly those in
[the pivot calculation](PIVOT_GAIN.md). No averaging assumption about
the relative order inside A conditional on F was needed.

One can optimise the bound by using arbitrary fixed prices z instead of
p on A. With D_z defined by substituting z in the maximum, the lower
bound on the same sum becomes

    zᵧ(1−pᵧ) + ∑_{x ∈ A} (zₓ−pₓ)tₓ − D_z(A).

This follows from the same two prefix inequalities. At A = E any
basis indicator has zero defect and yields the earlier basis test.

## What the defect measures

* With f(S) = r(S) − p(S), the realised defect is
  f(F) − min_{X ⊆ A} f(F ∪ X). It is always nonnegative.
* The reversed dual gives exactly the same expected defect. Its local
  minor is the dual of the local minor. By the dual rank formula its
  shortfall on X is the primal shortfall on A − X plus ρ(A) − p(A).
  The offset averages to zero because ρ(A) = |G ∩ A|.
* For an independent draw H from the optimum law, D(A) is at most
  the expected nullity of F ∪ (H ∩ A). Indeed conditional on F, the
  maximum of the expected shortfalls is bounded by the expectation
  of their maximum. With p replaced by the indicator of H, retaining
  only H ∩ A in the maximisation suffices, and nullity is monotone.
  Thus if swapping local pieces between two independent optimum bases
  usually preserves independence with small expected damage, the
  neighbourhood works. For a direct summand this cost vanishes.

## A connected example

Take the [lifted pairs](POSTERIOR.md#a-limit-of-the-slack-lower-bound)
with b pairs and at most k doubled pairs in a basis of size b,
1 ≤ k < b/2. This matroid is connected. Any k+1 complete pairs form
a circuit, and any two labels occur together in such a circuit.

Choose A to be one pair. Both marginals are 1/2. In the random block
order the local minor has rank zero with probability k/b, rank two
with probability k/b and otherwise rank one with neither label a loop
(the two partners are interchangeable). The corresponding defects
are 1, 0 and 0. Thus D(A) = k/b. In either direction the covariance
is at least 1/4 − k/b. For k/b ≤ 1/4 the two coordinates together
give gain at least 8(1/4 − k/b)². As k/b tends to zero this tends
to 1/2, the actual limiting gain, even when k grows like √b and the
earlier fixed-interval slack estimate vanishes at every scale.

## Checks

[LocalSignal.lean](../../LinearMatroid/LocalSignal.lean) proves the local
prefix rank identity from the independence and tightness counts, the
two-prefix inequality, the shortfall identities and the pair estimate.
Probability interpretations are written arguments.
[scripts/check_local_signal.py](../../scripts/check_local_signal.py) checks all neighbourhoods
and pivots for 64 small binary matrices under two laws each and a
sampled law on Vámos, including the dual identity. Run with Python 3.
