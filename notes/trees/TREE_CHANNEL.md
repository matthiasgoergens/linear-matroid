# Learning from the output law of a tree tester

[Testing a basis directly](FIBRE_REPLAY.md) drops the information
condition when the score holds against every realisation of the rival
on the same tree. Longer cycles can certify this stronger score.

A tree tester spends comparisons to propose where to look for
disagreements. Its output can have many independent random choices,
or globally dependent ones. We give a route around the common tree
for all hybrids required by [tree replay](TREE_REPLAY.md).

**Example of the criterion.** Suppose on each required matroid the
tester can have at most exp(O(n)) different output **distributions**
as the true order varies. Each distribution can have arbitrarily
large support. Suppose further that for each fixed order P and far
rival Q the chance a tree detects fewer than βn disagreements is
at most exp(−cn), with fixed β,c > 0. Then expected linear tester
cost implies expected linear comparisons for exact optimisation.

The tester can choose the witnesses afresh for every draw. It need
never name the law it samples. For example the law may depend only
on the optimal basis even if the tester itself cannot compute that
basis. No restriction on comparison batches is needed.

## Setup

Use strict orders and the [deletion score](TREE_REPLAY.md#what-counts-as-competition)
d(T,P,Q) at fixed width k. A far pair has
|G(P) − G(Q)| > n/192 for the greedy minimum bases. We require
the conditions uniformly on the instances, minors and duals used
by [prediction and repair](../repair/PREDICT.md). The conditions
below are sufficient. We have no universal tester satisfying them.

On input P draw t independent tester outputs, denoted together by
y, of joint law W_P(y). On their joined tree of at most tn tagged
occurrences run simultaneous packs at accuracy δ. Order copies by
P with public tie breaks. Write a_y(P) for the pack transcript.
The [order code](TREE_REPLAY.md#an-order-code-shared-by-all-hybrids)
applied to just these t trees gives

    #possible transcripts given y ≤ M = exp(O_k(n log(2+t/δ))),
    a_y(P) = a_y(Q)  implies  Σᵢ d(yᵢ,P,Q) ≤ δtn.

Indeed, use one maximising request graph per tree. Their union
retains width k and deletions count separately on the disjoint
occurrences. For the code, the early local sorts are determined by
an orientation on the n names with O_k(nt⁴/δ) edges, encoded by
indegrees. After ceil(log₂(2+t)) stages there are only O(n)
representatives, with the remaining sort costs summing to the stated
logarithmic bound per name. Empty trees can be skipped.

The learner remembers **only** y and the pack transcript. Discard
the comparisons and coins used to generate y. Run time here means
comparisons, with all unweighted inference free.

## Finite collision bound

Take any positive envelope w(y) ≥ max_P W_P(y) on the union of the
supports. Define

    C = Σ_y w(y),
    B = max over far P,Q of
        Σ_{y : a_y(P)=a_y(Q)} W_P(y) W_Q(y) / w(y).

Use B = 0 if there is no far pair. For any prior π, sample Q from
the posterior given the remembered observation. Then

    Pr[P,Q far]² ≤ M C B.                                    (1)

In particular the tester can distinguish rivals just by having
nearly disjoint output laws, even on trees with zero deletion score.

To see (1), index observations by o = (y,a). Put
u_o(P) = π(P) W_P(y) 1[a_y(P)=a], and let p_o be its sum.
Let e_o be the joint probability of this observation and a far pair.
Conditional independence gives

    p_o e_o = Σ_{P,Q far} u_o(P) u_o(Q).

This holds also for zero-mass observations. We have e_o ≤ p_o,
so e_o² ≤ w(y) b_o for b_o = p_o e_o / w(y). Sum by
Cauchy–Schwarz. The sum of w(y) over observations is at most MC.
The sum of b_o is at most B by interchanging the sums, since each
pair at y contributes for at most one common transcript.

[Lean](../../LinearMatroid/TreeChannel.lean) checks this aggregation
for a list of observations from the collision identity or inequality,
including zero-mass cells, over rational masses. The probabilistic
identities, code and comparison algorithm are written arguments.

## When a constant number of runs works

Choose w(y) = max_P W_P(y). If there are L different single-run
laws then C ≤ L **for every t**. Sum the maximum by bounding it
by the sum of one copy of each product law. Also B is at most the
largest probability, under P, of transcript agreement with a fixed
far Q, since W_Q(y) ≤ w(y).

Under the example assumptions take δ = β/3. Agreement requires
at least half the runs to score below βn. Thus B ≤ 2^t exp(−cnt/2).
For n ≥ 4 ln(2)/c this is at most exp(−cnt/4). Choose a fixed t
large enough that M C B ≤ 1/384². The linear exponent in t beats
the logarithm in the transcript count. Sort smaller instances directly.

Equivalently, the law-count assumption can be replaced by
log Σ_y max_P W_P(y) = o(tn) uniformly as t grows. The score tail
can be replaced by the corresponding bound on the overlap B.
In particular expected score ≥ 2βn and independent input coins
with squared bounded differences summing to O(n) suffice for the
tail by the same exponential moment argument as in tree replay.
No common layout over changed tapes is required.

## Paying in mutual information instead

Even exceptionally informative outputs can be allowed. Use natural
logs. Suppose the fixed-rival agreement probability under P is at
most exp(−γtn) for every far pair, and assume for every prior

    I(P ; y) = o(tn)

uniformly as t grows. More generally a sufficiently small coefficient
relative to γ suffices. Let O = (y,a) and draw Q from the posterior
as before. Replace the joint law of P,Q,y by the law with the same
P,Q marginal and y redrawn from W_P. In this reference law the
event of a far pair with equal codes has probability at most
exp(−γtn). In the real law its probability is the far probability f.
Binary data processing for relative entropy gives

    γtn f − ln 2 ≤ I(Q ; y | P)
                 ≤ I(Q ; O | P)
                 ≤ I(Q ; O) = I(P ; O) ≤ I(P ; y) + ln M.

The penultimate inequality uses conditional independence of the two
orders given O. The equality uses equality of their joint laws with O.
This explains why retaining the tester's full internal transcript
could be expensive. For instance, if a latent Z makes y independent
of P conditionally and H(Z) ≤ An, the information bill fits even
when the conditional law of Z varies continuously with the prior
parameters. One can also use a fixed preliminary comparison transcript
and apply the argument conditionally, averaging the information bills.

## From posterior prediction to optimisation

In either argument choose t so f ≤ 1/384 for all priors. The learner
predicts G(Q), missing at most n/192 + fn winners in expectation.
This is strictly below n/96. The finite minimax game can take actions
to be tables mapping remembered observations to rank-sized predictions.
The tester and pack algorithms are fixed, so their expected O(n)
cost holds pointwise for the mixture too. Round the finite mixture
within the slack. As usual one can use finite rational tester laws,
or truncate expected-cost testers at a sufficiently large multiple
of n with an arbitrary prediction on overflow after designing the
table. Fresh prediction and repair gives exact Las Vegas optimisation.

The [random-level obstruction](../lower-bounds/LEVEL_REPLAY.md) warns
against reasoning from a mean score alone. A level chosen by one
global coin can miss a fixed request family with substantial
probability. The exponential tail here is a substantive hypothesis.
