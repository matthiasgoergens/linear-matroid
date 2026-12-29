# Twelve reference bases on a local hard prior

[Five references](../prediction/PAID_BOX.md) use paid samples in arbitrary contractions and allow exact agreement on every common tight set after comparisons.

Fix any constant ε > 0. Supply a list of twelve bases of a matroid.
Require each label to belong to at least one and be missing from
at least one. Promise that in the hidden strict weight order

    Σ_j [r(P) − |P ∩ Bⱼ|] ≤ εn    for every cheap prefix P.     (1)

Only comparisons of original weights are charged. Even with both
the list and the promise, one can work on the [local hard priors](LOCAL_RECORD.md)
up to a vanishing failure probability. This lets us keep the local
prediction inequalities, the absence of short circuits and the
small-set expansion on **one and the same sequence**. Compare the
[two-base reduction](../pivots/FLAT_PREFIX.md), which gives fewer
bases but changes the matroid and order.

**Sufficient target.** On the promised inputs predict at least
γn membership bits in expectation with expected mistakes at most
1/16 times the expected number reported, using expected O(n)
comparisons on every promised order, for some constant γ > 0.
The procedure can specialise to instances where every nonempty
subset of size at most any fixed b is independent and coindependent.
This would imply the general expected linear comparison bound.

## All twelve at once

Suppose the general conjecture fails. Use the local record with
comparison price 1/R tending to zero. Let G be the true answer,
p its marginals and f(S) = r(S) − p(S). Since every pᵢ lies between
0.0867 and 0.9133, [face rounding](../cuts/FACE_ROUNDING.md)
at k = 12 gives twelve public bases with each label occurring
between one and eleven times. Write W(S) for their total gap.
These are design choices from the prior, independent of the actual
order. For all sets simultaneously,

    W(S) ≤ 12 f(S) + 3√(12n f(S)).

Indeed for 12 f(S) ≤ n the square-root term alone suffices.
Otherwise take h = 1 in the rounding bound.

By [hindsight slack](../pivots/HINDSIGHT_SLACK.md) and Jensen,

    E max_prefix W(P) = O(n log₂³(2R) / √R).

In particular (1) fails with probability o(1). More generally,
prepare any transcript T with expected comparison cost C and
consider **all** sets A filled to rank by every optimum in its
posterior support. If p' is the posterior marginal vector, then
simultaneously f(A) = p'(A) − p(A) ≤ ‖p'−p‖₁. The record's squared
movement bound and Cauchy–Schwarz give

    E max_A W(A) = O(n (C/(nR))^(1/4)).

For C ≥ nR use the trivial bound. Thus even a comparison experiment
designed knowing the references cannot cheaply exhibit a common
filled set with linear reference shortfall in expectation.

## Why the promise suffices

For the first target truncate the promised procedure at n√R
comparisons and abstain on timeout. It may be assumed to be a
tree with arbitrary behaviour off promise. Truncation loses o(n)
expected score on promised inputs by Markov. The complement costs
o(n) expected score since guesses concern distinct labels.
Consequently for q guesses and e errors,

    0.1735 E q − 2.001 E e ≥ (0.1735−2.001/16)γn − o(n).

Yet the local record bounds this by cost divided by R, at most
n/√R. This contradicts divergence. The extra restriction on sets
of size ≤ b holds eventually by the circuit and cocircuit bounds.

## An equivalent view by exchanges

For each Bⱼ match G−Bⱼ to Bⱼ−G along feasible exchanges at G.
Such a matching exists by the Hall argument in
[public density](../cuts/PUBLIC_DENSITY.md). Each pair is an
interval from a cheaper winner to a dearer outsider. Every label
appears in at least one and at most eleven intervals as an endpoint,
with a consistent role. At a prefix boundary exactly W(P) intervals
are live, regardless of which matchings were chosen. Thus all the
intervals together can be put on at most εn tracks on the promise,
with intervals on one track disjoint as half-open intervals. Use
greedy interval colouring, releasing right endpoints before assigning
new left endpoints. This describes a witness only. Neither the
intervals nor their endpoints' roles are given.

Alternatively use the [rank profiles](../exchanges/RANK_PROFILE.md)
of the supplied bases. The improving dots in each profile have the
same changed endpoints and the same simultaneous load at every cut.
Those dots need not be feasible exchanges. Reducing the maximum
load by one per linear pass still leaves too many passes. The
question is whether the multiple references allow us to bypass that
dependence while predicting only a subset of the bits.

[Lean](../../LinearMatroid/FaceRounding.lean) checks the integer
coverage constants and the abstract rounding recursion. The
probabilistic reduction and interval argument are written proofs.
