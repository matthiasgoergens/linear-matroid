# Suspend the whole flat

[Context-dependent suspensions](CONTEXT_SUSPEND.md) allow a different
known predecessor set per label, even on two supplied bases where
ordinary bounded rank already implies bounded cardinality.

The [nomination reduction](NOMINATION.md) asks for a reference basis
with many rows having few cheaper alternatives. We can replace their
**number by their rank**, measured in the original matroid.

**Sufficient condition for general linear comparisons.** Suppose that
on every input, in expected linear comparisons, we can choose a basis B
and a polarity such that in expectation at least δn insiders b satisfy

    rank { x outside B : B − b + x is a basis and x is cheaper than b } ≤ d

for absolute constants δ > 0 and integer d ≥ 0. In the dual polarity
use the dual rank and reverse the order. Then exact optimization
takes expected linear comparisons. The algorithm need not know
which rows qualify.

For example, take a coordinate basis of dimension m ≥ 2 over the
rationals. Add m cheaper columns (1,…,1) + t(1,2,…,m) at distinct
positive integers t. Every row has m improvements, every pair of
columns among the newcomers is independent, yet every row qualifies
with d = 2. The improving graph is complete bipartite. Contracting
parallel classes would make no difference.

## Nominations

Start with no suspended outsiders H. In each round numbered 0 through
d, every insider nominates the cheapest unsuspended member of its
fundamental cocircuit, including itself. Write W for the distinct
nominees, w = |W|. For the next round suspend **all outsiders** spanned
by H ∪ (W − B). Insiders remain available. Thus rank H grows by
at most w. Until a row nominates itself, its successive nominees are
independent, since each is outside the span of the earlier ones.
Once it nominates itself it continues to do so. Hence in round d
we have at least as many distinct nominees as qualifying rows.

Fix an integer k_d ≥ 2/δ and set k_{i−1} = 128 k_i² backwards.
Stop at the first round i with w ≥ n/k_i. Such a round exists
with probability at least δ/2, by the expectation hypothesis and
the bound of n on the number of qualifying rows. On failure repeat
with a fresh basis choice and fresh coins. This gives expected
linear overhead, since each round uses one set minima call.

At entry to round i with k = k_i,

    rank H ≤ n/(64 k²).

This starts at zero. If the preceding round failed, its starting
rank and the number of distinct nominees were each at most
n/(128 k²). The rapid growth of the denominators lets us afford
a different sampling rate according to the successful round.

## Restoring many suspended elements cheaply

As in [the projection proof](NOMINATION.md#2-keep-one-row-per-distinct-nominee),
retain one row per distinct nominee and provisionally contract all
other insiders. In this projection W is the optimum without H, so
W ∪ H suffices for the full projected answer. Its rank is w.
Projection cannot increase the rank of H.

Recursively solve just a rate 1/(8k) sample of H in the projection.
Use the Karger filter on H, keeping H' of size h. Every removed
label was spanned by cheaper labels of H, so remains rejected when
W is present. Conditional on the successful round,

    E pilot size ≤ n/(8k) ≤ w/8,
    E h ≤ 8k rank H ≤ n/(8k) ≤ w/8.

Now use the original nomination finish on W ∪ H'. In its dual of
rank h solve a fair half-sample recursively and filter. The expected
number of survivors conditional on H' is at most 2h. Every rejection
is a projected winner and hence a global winner. Contract these
certified winners in the **original** matroid and recurse on the rest.

The expected sum of the three recursive sizes is at most

    w/8 + E[(w+h)/2 + n − (w+h) + 2h] ≤ n − 3w/16.

Since w ≥ n/k₀ this gives geometric shrinkage. All calls have size
at most n. Even if a call repeats the parent size, truncating at
finite depth bounds total expected visited size by a geometric sum,
so termination is almost sure. The constants here grow very quickly
with d. Finding a uniformly good reference basis remains open.

[Nomination.lean](../../LinearMatroid/Nomination.lean) proves independent
growth over the row history, the threshold step, the net size bound
and the earlier restoration lemma. Sampling and algorithm composition
are mathematical arguments.
