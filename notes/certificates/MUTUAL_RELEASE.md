# Counting unresolved exchanges exactly by undoing swaps

Take a reference basis B. Release its members independently at rate a
and its complement X at rate t, both positive. Set c = (1−a)/a and
d = (1−t)/t. Write F(S) for the minimum basis agreeing with B outside
the release set S. Use a strict order throughout. Put

    k(S) = |F(S) − B|,       K = E k(S).

At F(S), a label is sensitive if releasing it alone changes the answer.
Let L count improving exchanges between two nonsensitive labels. This
is exactly the [residual edge count](FREE_ROWS.md). Indeed neither
endpoint can be sampled. Two sampled endpoints would contradict
optimality, and just one would make the other sensitive.

**Theorem.** In the sampled solution, count pairs b in B − F(S) and
x in F(S) − B for which freezing either label undoes the same swap,

    F(S − b) = F(S − x) = F(S) − x + b.

Write M for the expected number of these mutual pairs. Then

    E L = cd M,             M ≤ min(a ∂K/∂a, t ∂K/∂t) ≤ K.

The mutual pairs form a matching. They can be found in expected O(n)
comparisons given the sample solution. For every wrongly excluded row
find the most expensive exchangeable sampled winner and for each new
winner find the least expensive exchangeable sampled loser. These are
ordinary [set extrema](../../THEORY.md#verification-and-sampling) on the
sample minor. Keep the reciprocal choices. Single-element reoptimisation
is valid by the fundamental circuit rule and its reversed dual.

## Four faces

Fix all coins except b in B and x in X. Write F₀₀ for the solution
with neither released, F₁₀ and F₀₁ for the two single releases, and
F₁₁ for the double release.

An edge counted at the bottom has F₁₀ = F₀₁ = F₀₀. Releasing both
changes the solution since their swap improves it. The new solution
must disagree with B on both labels, since otherwise it was already
available on an intermediate face. The single-element exchange rule
from either intermediate face gives F₁₁ = F₀₀ − b + x.

Conversely a mutual pair at the top has equal intermediate optima.
That common basis agrees with B on both labels and is therefore the
bottom optimum too. The improving swap survives at the bottom and
neither label is sensitive. The bottom and top have relative masses
cd and 1. Sum over other coins and pairs. This also covers a or t
equal to one without conditioning on zero-probability events.

For the derivative bound, increasing the release set by one changes k
by zero or one. Releasing a row can only remove that row in a change,
and releasing an outsider can only add that outsider. Differentiating
the finite product expectation in the row rate, one coordinate at a
time, gives

    a ∂K/∂a = E ∑_{b in S ∩ B} (k(S) − k(S − b)).

Every mutual pair contributes one, and only a missing row can
contribute. The same argument on X proves the other bound.

## Consequences

**Testing a basis.** If G is the original optimum, then

    |G − B| ≤ (1+c+d) K + cd M.

At F(S) all improving edges are covered by sensitive labels and one
endpoint per residual edge. By [improving cuts](../exchanges/IMPROVING_CUTS.md)
with singleton blocks this bounds |G − F(S)|. Add k(S) and average,
using the single-coin counts cK and dK for the two sensitive sets.
This is an expectation bound. One observation need not upper-bound
the error. Disjoint wrong parallel pairs attain equality, since each
pair contributes at the top precisely when both labels are sampled.

**A weaker sufficient condition at equal rates.** On every input of
two supplied bases of size q, choose B in expected O(q) comparisons.
At rates a = t = p it suffices to have

    K ≤ η p q,               M ≤ C p² q.

For any fixed C ≥ 1 choose r = ceil(4C), A = 97^(r+1),
δ = 1/(4A), η = 1/(4A) and p ≤ δ/1000. As before it suffices to
achieve the guarantees at one such constant p. Indeed the expected
number of retained rows is at least (1−η)q, the expected suspension
bill at most ηq, and the expected residual edge count at most Cq.
Thus in expectation at least q/2 retained rows have at most r residual
improvements. The [nomination and recursion calculation](FREE_ROWS.md#how-to-turn-the-sparse-rows-into-guesses)
gives expected score at least δq and total child size factor below one.
This separates the linear-in-p budget for changes from the quadratic
budget required only for mutual pairs.

For example put a fraction η/2 of the rank in one balanced uniform
summand with expensive reference half, and the rest in wrong parallel
pairs. In the uniform summand every missing row has the same favourite
winner to evict, so at most one pair is mutual. For p ≤ η/2 and
q ≥ 1/p² the displayed bounds hold with C = 2. Yet for fixed p as
q grows the uniform summand alone contributes asymptotically ηpq/2
changes. A quadratic bound on all changes with a fixed coefficient
would fail for sufficiently small p. The example illustrates the
estimates for this B and is easy to solve directly.

The reference-basis construction for general inputs remains open.
[MutualRelease.lean](../../LinearMatroid/MutualRelease.lean) proves the
four-face equivalence under persistence of optima, the matching step
under single exchange, the conditional mass identity and the distance
arithmetic. The interpretation using matroid exchanges, derivatives
and algorithmic composition are written proofs. The
[enumeration check](../../scripts/check_free_rows.py) verifies both directions,
matching, the exact weighted equality and both derivative counts.
