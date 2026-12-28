# One sorted sample tests exponentially many predictions

[Two-sided samples](../exchanges/PROFILE_BUDGET.md) contain an independent
thinning of the original error intervals, possibly stretched.
Completing the sample on one side pays its entire rank rectangle
count out of the decrease in the original count.

Let G be the minimum basis in a fixed strict order on n labels. Write
d(B,G) = |B − G| for the number of mistakes of a proposed basis B.
One random sample suffices to test every candidate on a list, even
when the list is too large to afford one comparison per candidate.

**Theorem.** Given a nonempty list of L bases with best error k, we
can return a listed basis of expected error at most

    2 (k ln 2 + ln L) / p²

using at most p n ⌈log₂ n⌉ expected weight comparisons, for 0 < p ≤ 1.
We need neither k nor a promise. The expectation is over fresh coins
for each fixed order and list. The algorithm may do exponential
unweighted work.

Thus with linear comparisons we can obtain arbitrarily small constant
expected error fraction for

    k + ln L = O(n / log² n).

The constants in the comparison budget may depend on the desired
fraction and the constant in this hypothesis. The list can be built
adaptively before the sample is drawn. In particular, by
[prediction and repair](../repair/PREDICT.md), lists of this quality constructed
in expected linear comparisons on every minor would solve the general
problem. The [batched duel](../prediction/DUEL_BATCH.md) remains useful where much
better accuracy is needed for a shorter list.

## The test

Include each label independently with probability p in A. Sort A
once by mergesort. For every candidate B compute the local penalty

    e_B = |greedy((M / (B − A)) restricted to A) − B|

using this order. Rank tests and filtering the sorted list are free.
Return a minimiser of the penalty. The [local completion lemma](../prediction/LOCAL_LIST.md)
gives e_B ≤ d(B,G) pointwise. In particular the returned penalty is
at most k. The issue is whether an inaccurate candidate can look good.

## Two independent thinnings

**Lemma.** For fixed B, the sampled penalty stochastically dominates
Binomial(d(B,G), p²). Equivalently one can couple them so the penalty
is at least the binomial count on every outcome.

First reveal just the coins of B. Contract B − A and keep all outsiders.
The remaining rank is |B ∩ A|. A sampled member of B that lost globally
still loses, since its greedy test now conditions on a superset of
the earlier labels. Thus at least

    j = |A ∩ (B − G)|

outsiders win in this projection. Pick any j of these winners by a
fixed rule before seeing the outsider coins. Each retained one still
wins after restricting the outsiders to the sample, by diminishing
returns. Their retained count conditional on the insider coins is
Binomial(j,p), and j itself is Binomial(d(B,G),p). This proves the
claim. No exchange matching between the two bases is needed.

For disjoint parallel pairs the bound is exact. Each wrong choice
is exposed precisely when both labels of its pair were sampled.
In particular the square in p is necessary for this test. The
couplings for different candidates need not be jointly independent.

For 0 ≤ z ≤ 1 this proves

    E z^e_B ≤ (1 − p² + p² z)^d(B,G).

At z = 1/2, multiply by exp(p² d(B,G)/2) and use 1−u ≤ exp(−u).
The resulting quantity has expectation at most one. Sum over the list
and retain the term for the returned candidate H. Since e_H ≤ k,

    E exp(p² d(H,G)/2) ≤ L 2^k.

Jensen gives the stated error bound. Markov gives the same bound with
ln(1/δ) added inside the parentheses except with probability δ.
For linear cost choose p = min(1, C/⌈log₂(n+1)⌉). At p=1 the penalty
is exact, and sorting the whole input in this branch costs at most Cn.

## Consequence for hard priors

On the [record priors](../prediction/RECORD_RATE.md), after any O(n) expected
comparisons and exact calls of expected total size o(n), **no**
adaptive list with k + ln L = O(n/log² n) can hit the radius-k ball
of G with probability bounded below by a positive constant.

Indeed let the hit probability be at least β. For any fixed ε > 0
choose C large enough to make the conditional expected error at most
εn/2 on each covered order and list for large n. The sampled prediction
hits radius ⌊εn⌋ with probability at least β/2 by Markov. Apply (2)
of the record argument with one prediction. Its probability is at most

    O(a(1+C) + o(1) + ε(1+log(1/ε))²),

where a tends to zero. First take ε small in terms of β, then fix C,
then take n large. This is a contradiction. The sample was independent
of the list even though the list may depend on earlier comparisons.

## A second interpretation using information

Let T consist of A and its sorted order. Under **any** prior, let
qₓ = Pr[x ∈ G | T] and measure information in nats. For p < 1,

    I(G;T) ≥ −ln(1−p²) E ∑ₓ qₓ(1−qₓ).                         (1)

To see this, draw H independently from the posterior given T. It has
the same marginal law as G. Write Π for the full input order. Compare
the joint law of (Π,A,H) with the law having the same independent
Π,A but drawing H independently from the prior basis law. The relative
entropy is I(H;Π,A) = I(H;T) = I(G;T), since T is a function of Π,A
and suffices for drawing H.

Condition instead on Π,H in the relative entropy chain rule, dropping
the nonnegative divergence of their joint marginal. In the independent
law A still has its original coin distribution. In the actual law A
must satisfy e_H = 0, since H has a completion with the observed
order. By the lemma this event has independent probability at most
(1−p²)^d(H,G) for each fixed Π,H. Restricting support to an event of
probability u costs at least −ln u in relative entropy, by conditioning
the reference law on that event. Average over Π,H. Given T the two
bases are independent posterior draws, hence their expected distance
is exactly the expected remaining variance in (1).

So either the sample reduces membership variance or it learns about
the joint basis. These are different currencies, as the
[rare-scale example](../prediction/RARE_SCALE.md) illustrates. In particular if
a prior has V > n/192 and H(G) = O(n/log² n), a suitable fixed C
makes the remaining variance at most n/384. This yields a positive
learning rate directly, without knowing a list. The argument uses
the entropy of the answer, distinct from the [entropy of the input
permutation](../entropy/ORDER_ENTROPY.md).

## Checks

[Lean](../../LinearMatroid/SharedSample.lean) proves the two deterministic
inequalities, independence from the outsider mask, the thinning
identity and the generating-function inequality for rational p,z.
The basis hypothesis gives the contracted rank equality for every
insider mask. The coupling, exponential estimates and information
argument are written proofs. [Enumeration](../../scripts/check_shared_sample.py)
checks the entire cumulative distribution in 8,700 binary cases,
including equality on every order of three parallel pairs.
