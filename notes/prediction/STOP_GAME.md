# One linear feasibility test for both sides of the comparison question

[Shuffling a public list](SHUFFLED_LIST.md) reduces expected linearity to
predicting five sixths of the bits with subexponentially small or better
success probability on many copies with known order counts.

Fix an integer L ≥ 1. Think of a comparison as costing 1/L of a
correct guess. Can we make a profit, even a tiny one, by naming
some winners and losers? We can choose how many to name after
seeing the comparisons and walk away empty-handed on bad branches.

**Theorem.** For a nonempty matroid on n labels the linear system
below either

* gives a distribution under which every exact solver costs at
  least Ln/2 comparisons in expectation, or
* is infeasible and gives a randomised partial predictor with
  strictly positive expected profit on **every** order.

If the second case holds through size N, exact Las Vegas optimisation
through N costs O(Ln) expected comparisons on every order. Consequently
the general conjecture is equivalent to one fixed L making the system
infeasible for every nonempty matroid. Conversely, feasible examples
for unbounded L disprove it. This gives constant-factor control of the
worst cost per label across all sizes through N.

The distinction from the [variance test](DECISION_TEST.md) is that
**the distribution itself is a variable in the same linear system**.
We only need states reachable within Ln comparisons. The proof uses
[batch forcing](BATCH_SPILL.md) and [prediction repair](../repair/TICKET_REPLAY.md).
The unbounded quantifier over matroids remains.

## The system

Use strict cheap-first orders with public tie breaks. A state P is
a partial order reached by at most D = Ln comparisons, taking transitive
closure. Write P⁺, P⁻ for the two refinements comparing an incomparable
pair. Index states also by remaining budget d, starting at (∅,D).
Include only reachable state-budget pairs.

Choose unknown nonnegative masses w on the n! permutations summing
to one. Write m(P) for the sum on extensions of P, and u(P,x) for
the same sum restricted to orders on which greedy takes x. Both are
**linear** in w. The unweighted matroid determines all coefficients.

Give each state a credit B(P,d) and each label a nonnegative
allowance z(P,d,x). Impose

    B(∅,D) = 0
    B(P,d) ≥ sum over x of z(P,d,x)
    z(P,d,x) ≥ 12 u(P,x) − 11 m(P)
    z(P,d,x) ≥ m(P) − 12 u(P,x)
    B(P⁺,d−1) + B(P⁻,d−1) ≤ B(P,d) + m(P)/L

for every available comparison when d > 0 in the last line. There
are no conditional probabilities or products of variables. One can
average any solution over the automorphism group of the matroid.
Rational feasibility suffices, so a witness prior can even be a
uniform draw from a multiset.

## Why it works

A stop names k distinct labels as in or out, making e errors. Its
score is k − 12e. A correct guess earns one, a mistake loses eleven.
For a given state the best unnormalised score is the sum of the
smallest feasible allowances. Each label can be guessed either way
or skipped. At positive mass, naming a label pays strictly only
above 11/12 conditional confidence.

For fixed w take the least credits by backward induction. At each
state take the maximum of the stop score and every sum of child
credits minus m(P)/L. This equals the best unnormalised expected
profit (score less comparison cost), since optimal continuations
can be chosen independently. The empty report earns zero. Thus
feasibility says precisely that some prior blocks every profitable
experiment. Certain queries can be pruned. Zero-mass branches are
harmless.

For an exact solver of mean cost c under this prior, interrupt after
D comparisons, reporting all labels if finished and none otherwise.
Its profit is at least

    n(1 − c/D) − c/L = n − 2c/L.

The certificate applies after fixing coins and averaging, giving
c ≥ Ln/2. This direction needs no repair theorem.

If infeasible, each prior admits a positive-profit tree. The maximum
over the finite set of trees is continuous in the prior, hence its
minimum on the simplex is strictly positive. Finite minimax gives
one mixture attaining a positive margin on every order. A rational
approximation preserving positivity suffices. The margin can depend
arbitrarily badly on the matroid.

## Why even a tiny margin suffices

On each current minor run its mixture with fresh coins. Contract
guessed winners and delete guessed losers. Repeat on the remaining
labels, even if there were no guesses. For each fixed input, conditional
on the past, the expected number removed strictly exceeds

    12 E errors on this minor + E comparisons / L.

There are finitely many minors through a fixed size and orders on
them, so the expected decrease while nonempty has a positive minimum
for this size. Summing up to a finite horizon gives finite expected
termination time. Summing the displayed charges gives at most n/12
expected local errors and at most Ln expected comparisons. No lower
bound on the margin enters either estimate.

Forcing the guesses changes at most e other membership bits in the
residual answer. Thus the assembled mask has at most twice the sum
of local errors, even if individual labels change repeatedly. Its
expected Hamming error is at most n/6 < 0.174n. Apply ticket repair
with a fresh predictor on each request. At fixed accuracy its cost
is linear in the predictor rate plus a constant, and all requests
stay within the size ceiling, as in [local record](LOCAL_RECORD.md#put-a-price-directly-on-errors-and-comparisons).

For a shorter proof replace 12 by 192 throughout, and 11 by 191.
Then the mask has expected error at most n/96. Trim or pad to rank.
The number of missed winners is at most the original Hamming error
in either case. The [three-child repair](../repair/PREDICT.md) suffices.

## What to try to prove

At the root every marginal must lie in [1/12,11/12]. Along any
single path the credit is at most the sum of the visited parent
masses divided by L. More strongly, at any stopping frontier the
**sum** of the credits is bounded by the expected comparisons so
far divided by L. Finding many highly predictable labels on rare
but disjoint exits can therefore refute feasibility even when no
single path violates its bound. The challenge is proving such an
exit strategy uniformly, or building compatible credits across
all the possible comparison choices. A few feasible finite examples
cannot settle this.

[Lean](../../LinearMatroid/StopGame.lean) proves the equivalence between
the local credit inequalities and blocking all adaptive experiments
for an abstract finite-action game with rational rewards and tolls.
It also checks the one-step error arithmetic. The identification of
the rewards, minimax, stopping argument and repair composition are
written proofs.
