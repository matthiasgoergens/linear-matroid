# What would decide the linear comparison question?

[Paired parity](PAIR_PARITY.md) reduces the question to guessing a single bit with any fixed advantage over chance.

[Predicting random group parities](PARITY_GROUPS.md) also suffices, even for arbitrarily slowly growing numbers of output bits.

[One linear feasibility test](STOP_GAME.md) searches jointly for a hard
prior and credits, using only partial guesses and linear depth.

We mean exact Las Vegas optimisation with an absolute expected
comparison bound on each order. Here is a two-sided test, using
[posterior prediction](POSTERIOR.md). The negative direction can
be phrased using local inequalities only, even though it has to
resist every adaptive experiment.

Fix a matroid, a prior on strict orders and a positive number a.
Let S range over nonempty subsets of the support obtainable by
conditioning on comparisons, starting at the full support Ω.
At S let pᵢ be the conditional probability that i wins and put

    V(S) = ∑ pᵢ(1−pᵢ).

Only consider roots with V(Ω) > n/192. For a comparison splitting
S into two nonempty children write E for the conditional average
over those children, denoted by S′.

**Negative certificate at price a.** Assign one number B(S) to
each state such that

    B(Ω) = V(Ω),       0 ≤ B(S) ≤ V(S),
    B(S) ≤ a + E B(S′)     for every splitting comparison.

The general linear conjecture is false **if and only if** such
certificates exist for arbitrarily small a. No uniform description
of B is required. These are finite linear inequalities once the
prior is fixed.

Indeed telescope until an exact tree stops. Its leaves have V = 0,
so expected cost is at least V(Ω)/a > n/(192a). This holds after
fixing the coins of an almost surely correct randomised tree and
averaging. One may prune certain comparisons.

Conversely compute the largest feasible B without the root equality,
working up by support size. Take the minimum of V(S) and the cheapest
a + E B(S′), with only the first option at a singleton. This is
exactly the least expected terminal variance plus a times expected
comparisons over experiments allowed to stop anywhere. If for
some absolute a the root equality is always impossible, every
uncertain prior admits an experiment with

    V(Ω) − E V(leaf) > a E comparisons.

The left side is the expected sum of squared changes in membership
probabilities. [The minimax and repair argument](POSTERIOR.md#an-equivalent-conjecture)
turns this into a single worst-input linear expected solver. This
proves the converse.

## What a lower bound would have to pay for

Equivalently set D = V − B. Begin with zero credit D at the root.
Each comparison earns a units. Its immediate variance drop plus
expected remaining credit cannot exceed current credit plus a.
An uninformative comparison can buy a very informative next one.
Thus checking only that initial comparisons have tiny gains misses
the central issue. In a proposed construction one can instead
work backwards from states where the solution becomes easy,
checking whether enough credit has accumulated to pay for them.

There is a useful falsification test. At any state S where the
remaining problem can be solved at expected cost C(S), necessarily
B(S) ≤ a C(S). More generally for *any* stopping rule reaching states
S after expected cost c,

    V(Ω) ≤ a c + E min(V(S), a C(S)).

For example suppose on an event of probability p the transcript
gives an exact decomposition into subproblems of total size ≤ Kn,
each solvable at rate A. Then the expected credit there, counting
zero off the event, is at least

    E[1_event V(S)] − p a A K n.

Since E D(S) ≤ a c, even rare easy exits matter if their probability
is large compared with their discovery cost divided by n and the
residual variance on those exits is high. For approximate exits
replace a C(S) by a C(S) plus expected Hamming error of the
resulting membership mask, since terminal variance is bounded by
that error. This permits guesses without certifying any winner.

This test does not give a finite cutoff on n. Solving it for a few
sizes cannot establish either asymptotic answer.
