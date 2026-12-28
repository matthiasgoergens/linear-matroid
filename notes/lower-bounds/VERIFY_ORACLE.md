# What do failed verification reports reveal?

A candidate basis by itself imposes no restriction on a comparison
algorithm. It can ignore the candidate. Conversely, an informed helper
can give the optimum as the candidate. A meaningful lower bound needs
to specify who picks the candidate and what information comes back.

## A report interface

Minimise on the uniform matroid U(r,2r) with distinct keys. At each
round the algorithm proposes any r labels B, chosen adaptively. It learns

* whether B is optimal,
* the heaviest insider x, and
* the lightest outsider y.

This supplies every best single exchange partner in both directions.
On failure it also supplies the best improving swap, replacing x by y.
Even the improvement flags for every such best exchange are determined
on the hard transcripts below. The basic oracle returns just the three
fields above. The algorithm sees no internal comparison trace and has
no other weight access. The goal is to classify k distinct labels as
members or nonmembers of the true lightest half, with no errors. The
algorithm chooses which labels.

**Exact deterministic complexity: ceil(k/2) reports** for 1 ≤ k ≤ 2r.

Upper bound. On failure, x has at least r cheaper labels (the other
insiders and y). Similarly y has at least r heavier labels. Thus x is
out and y is in. Swap them and ask again. Every previously certified
winner stays inside and every certified loser outside, so the next
failure certifies two new labels. Success settles everything.

Lower bound. Maintain an ordered light prefix L and heavy suffix H
with an entirely unordered middle. For each query, if the middle has
an outsider, append one such label to L. If the middle has an insider,
prepend one such label to H. Each end grows by at most one. After
q < r queries, neither end can contain a whole side of the candidate
partition. Hence the lightest outsider belongs to L and the heaviest
insider to H, even if one of the two extensions was unnecessary. Both
are fixed across all middle permutations and the query fails. Earlier
reports persist because we only restrict earlier completions.

There are at least 2r−2q middle labels. Every one can be put first
or last in that middle and so can belong to either half. The transcript
therefore certifies at most 2q answers. Any early stopping policy can
be padded with arbitrary legal queries to a fixed budget. This gives
the matching lower bound.

[VerifyOracle.lower](../../LinearMatroid/VerifyOracle.lean) proves the
adaptive lower bound, constructing one common transcript with two
opposite completions for every ambiguous label. The upper bound and
probabilistic extensions below are written proofs.

## Even short hints and randomisation do not suffice

Let a helper knowing the entire order supply b bits before the first
query. The algorithm may use randomness. Under a uniform random order,
if it makes at most q reports and succeeds with probability at least
2/3, then **b + q = Ω(k)** as k grows. Consequently with no advice a
zero-error solver needs Ω(k) expected reports on some input. This
holds even if we only require correctness and the cost bound on average
over uniform inputs in the bounded-query statement.

Fix the random tape and one possible hint. For now run that strategy
on an unconditional uniform permutation, whether or not the hint
would have been sent. Cap it at q queries and let failure to produce
k classifications count as failure. Extend it arbitrarily to a legal
policy on histories incompatible with the hint.

Simulate a report by exposing the permutation from the light end until
the lightest outsider is known, then from the heavy end until the
heaviest insider is known. Skip a search if the relevant end already
contains its answer. Given the exposed ends, the middle remains uniform.
These exposures are private to the analysis. Stop the simulation at
s = floor(k/8) exposures, so s ≤ r/4. Up to that point every completed
report is a failure, since its lightest outsider precedes its heaviest
insider. In each active search at least r−s labels of the desired kind
remain among at most 2r unknown positions. Each new exposure ends its
search with conditional probability at least 3/8.

Suppose q ≤ s/8. Reaching the cap requires at most 2q ≤ s/4 successful
search endings in s exposures. Pad after early termination with artificial
successes. Coupling to independent coins of probability 3/8 bounds the
cap probability by Pr[Bin(s,3/8) ≤ s/4] = exp(−Ω(s)). For instance,
generate an independent uniform number at each step and declare success
when it falls below the conditional success probability, then sample
the exposed label given success or failure.

Below the cap at least k−s guesses concern the unexposed middle.
Take any s of those guesses. Conditional on the ends and previous
correct guesses, each has probability at most r/(2r−2s) ≤ 2/3 of
being correct. Thus the fixed strategy succeeds with probability
at most exp(−Ω(s)) + (2/3)^s. Union-bound over 2^b hints **before**
averaging the random tape. Constant success requires b = Ω(k) or
q > s/8. For the expected-query consequence, truncate a zero-error
algorithm at three times its mean and apply Markov's inequality.

The same proof allows an extra c ordinary yes/no comparison answers
at arbitrary times, by guessing their sequence together with the hint.
It gives b + c + q = Ω(k). This last bound is useful for identifying
the interface limitation, not a superlinear comparison lower bound.

## Scope

With full comparison access ordinary selection already solves this
matroid in linear comparisons. Charging a fresh linear scan for each
of linearly many reports would be quadratic, but reusing internal
comparisons can change that accounting completely. The theorem does
not rule out algorithms that use a rich partial order from previous
verification, several simultaneous exchanges, or queries to other
minors. It isolates the information lost when only best partners and
the optimality bit survive.
