# Two forecasts at the Karger sampling threshold

[Smaller samples](SELECTIVE_TILT.md) quantify the remaining uncertainty even after a paid solve at rate just below one half.

Use the [exact feedback prior](../prediction/FEEDBACK.md) with
comparison rate R through size N, and let n,r denote its size and
rank. A hard prior need not have rank near n/4. The tradeoff below
becomes strongest there and also applies in reversed dual order.

Draw a fair product sample S independently of the order. Write F(S)
for its greedy basis. Let K(S) contain each label that raises rank
over its cheaper sampled predecessors. For a **fixed order** define

    A = {x : Pr_S[x in K(S)] ≥ 1/2}.

This hidden mask depends on the order alone. It contains the full
optimum G. Consider two forecasts.

1. Seeing S but before seeing F(S), give at most L masks for A.
2. After seeing F(S), give at most L masks for G. You can compute
   K(S) and all [single-toggle changes](FILTER_CHANGES.md) with the
   usual linear expected comparison overhead.

Allow C total expected additional comparisons anywhere, before
or after the sample answer. Let p₁ and p₂ be the probabilities that
the respective lists come within **n/50 membership errors**. For
r ≥ n/5 and L ≥ 1,

    p₁ + p₂ = O( (r/n − 1/4)₊ + (1+C/n+log₂(2+ln L))/R ).    (1)

In addition the expected fractional Hamming distance between K(S)
and A is O(√((r/n − 1/4)₊ + 1/R)), even without the lower rank
assumption. In particular if the exact record approaches quarter
rank and R diverges, the filter becomes stable from sample to sample.
Yet even after giving the client the sample answer and the filter,
a constant list rarely predicts G well. The first forecast concerns
a different target. The client cannot predict the stable mask well
before the sample answer, even with the identities of the sample
labels available. This complements [replay](MASK_REPLAY.md), which
controls weak bit predictions for a different choice of prior.

## Spending the savings twice would be incorrect

Use two actual requests. Buy F(S), then solve on K(S) minus the
distinct sampled winners displaced by at least one single insertion
of an outside label. Every removed label is a certified loser, so
the second answer is G. Both the filter and the victims cost expected
O(n) extra comparisons by [the insertion argument](MASK_BOUNDARY.md).
Restrict the first forecast to S and the second to the final ground
set, respectively. Let H be the expected sum of request sizes on
which those restricted forecasts hit at 10% error.

Write d = r − E rank(S), v for the expected number of distinct
victims and z = E|K(S)| = 2(r−d). The equality follows because each
filter bit ignores its own sample coin. The expected requested
volume is n/2 + z − v, so the feedback inequality gives

    2d + v + H/48 ≤ 2r − n/2 + O((C+n log₂(2+ln L))/R).       (2)

In particular taking no forecasts and no extra comparisons bounds
d+v by O(nη), where η = (r/n − 1/4)₊ + 1/R. This also shows
r/n ≥ 1/4 − O(1/R) on the exact record. On every second-stage hit
in the original metric the restricted list hits, since the final
ground contains at least r ≥ n/5 labels. This charges at least
np₂/5 to H.

## Why a sample-dependent first forecast still works

Condition on the order π alone. For an independent copy T put
D_π = E[|K(S) △ K(T)| given π], and use v_π,z_π for the corresponding
conditional means. The [boundary inequality](MASK_BOUNDARY.md)
gives D_π² ≤ 8z_π v_π. A bit with probability q disagrees with its
majority with probability min(q,1−q) ≤ 2q(1−q). Consequently

    E[|K(S) △ A| given π] ≤ D_π,       E D_π² ≤ 8n v.

This proves the stability assertion. A direct Markov estimate on
the disagreement would lose a square root in (1). Instead discard
orders with D_π > n/50, of probability O(v/n). On all other orders

    X = |F(S) △ (S ∩ A)|

has conditional mean at most n/100, again by independence of each
bit from its own coin. Flipping one coin changes F(S) by at most two
bits by greedy insertion, and S ∩ A by at most one. Thus X has
bounded differences three even though an entire K(S) can change
violently. The bounded differences inequality gives

    Pr[X > n/50 given π] ≤ exp(−2n/90000).

Also |S| ≥ 2n/5 except with exponentially small probability. On
these good events, **any** mask within n/50 of A restricts to one
within n/25 ≤ |S|/10 of F(S). The implication is simultaneous, so
the mask may depend on the coins and comparisons. The contribution
to H from the first request is at least

    (2n/5) (p₁ − O(v/n) − exp(−Ω(n))).

Combine with (2). The exponential term is O(1/R), since the exact
record matroid can be sorted in O(n log(2n)) comparisons. This
proves (1). The feedback bound was stated for finite clients.
Expected finite comparison procedures follow by truncating at an
increasing cap, finishing by sorting on overflow and taking limits.
Equivalently prune repeated queries in the finite decision problem.

[Lean](../../LinearMatroid/Feedback.lean) checks the quarter-rank
accounting, majority and transfer inequalities. Concentration and
the probabilistic application of the feedback rule are on paper.
