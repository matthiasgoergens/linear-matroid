# Two disjoint bases suffice if we only guess winners

[Quarter replay](../projections/QUARTER_REPLAY.md#a-comparison-problem-left-by-the-reduction) permits asking for disjoint exchange pairs with a feasible sequence of transfers instead of isolated guesses.

[The surplus game](SURPLUS_GAME.md) allows projections instead of winner guesses by widening the rank window.

[Flat prefixes](FLAT_GAME.md) can now be required as well for the universal problem.

The [ordinary report game](REPORT_GAME.md) allows reports in both
directions. Here is a smaller family for a **one-sided** game.
All reductions to this family are by minors and possibly one initial
duality. No padding, duplication, truncation or preparatory weight
comparisons are needed.

Fix a price t > 0. An instance consists of a nonempty matroid and
a prior on strict orders. The player knows both, compares adaptively
and names a subset of labels as winners. Write q for the number named,
e for the number outside the actual minimum basis G, c for comparisons.
The empty report is legal. Win if

    E[q − 32e − tc] > 0.                                      (1)

**Decision theorem.** For universal linear expected comparisons it is
necessary and sufficient that some fixed positive price always admits
a win on the following instances.

* There are n = 2r labels and rank r. Every nonempty proper subset X
  satisfies **2r(X) > |X|**. Thus we can supply two complementary
  bases by matroid partition. The dual has the same strict inequality.
* No nonempty proper set is filled to rank by every possible answer.
* For each C of positive rank below r, let U(C) be the union over
  the support of the optimum bases of M/C, using the induced orders.
  Then **|U(C)| > 2(r − r(C))**.

In particular, for r ≥ 2 every label can still win after any single
other label is contracted. The orders witnessing different wins may
differ. These conditions give no uniform probability lower bound.

The same price works throughout the reduction to the ordinary game.
Through size N ≥ 2 the supremum of winning prices here is Θ(1/A(N)),
where A(N) is the worst optimal Las Vegas comparison rate through N.
The result applies within any minor-closed class if the tests are
allowed on the class and its dual (use 1+A(N) for degenerate classes).

## Why a smallest obstruction is so constrained

Suppose the ordinary game fails at t. Choose the polarity with rank
at least half, dualising and reversing the order if necessary. Any
winner report in this polarity would have been a legal ordinary
report, so the one-sided game fails too.

Choose a smallest nonempty failing instance of rank at least half.
One can minimise just among the induced minors of this oriented
instance with their marginal order laws. A singleton of sufficient
rank wins for free. We will use the following rule repeatedly.

> No smaller nonempty minor of rank at least half its size can have
> all its winners lift on every order in the support.

Otherwise run its profitable experiment. Every comparison is available
at the same cost. Every local correct guess stays correct globally,
so the payoff can only increase. Knowledge of the marginal order
law is free. The reduction never needs to identify the realised
order or test guesses. This is why we ask only for winners.

**Contract.** Winners of a contraction always lift, since contracting
adds greedy predecessors. If 2r > n, contracting one label leaves
rank at least r−1 ≥ (n−1)/2. So 2r = n. Contracting any nonempty
proper X must now give

    2(r − r(X)) < n − |X|,

the claimed strict inequality. It also implies connectivity. A
nontrivial direct sum would have strict inequalities on both parts
whose sum is an equality. For n ≥ 4 both the matroid and its dual
are simple, by applying strictness to singletons and pairs.

**Restrict.** If X is always filled to rank, the greedy winners of
the restriction are exactly G ∩ X. Indeed they contain these labels
by persistence, and their counts agree. For nonempty proper X this
would be a smaller lifting problem of rank above half. Equivalently
the marginal vector lies in the relative interior of the base
polytope. Also, the cheap prefixes common to all support orders can
only be the empty and full sets.

**Contract and trim.** In M/C restrict to U(C). Every induced order
keeps its entire basis, so rank stays r−r(C) and all winners lift.
This minor is nonempty and smaller. Its rank must be below half.
For C a singleton, |U(C)| > n−2 forces all n−1 remaining labels.

More generally, for **every** nonempty proper X and disjoint C with

    2(r(C ∪ X) − r(C)) ≥ |X|,

some support order has a winner of (M/C)|X outside G. For the
universal problem one may minimise over all matroids at once and
replace this minor by **any** matroid on X of rank at least half.
For example if n > 2, for every pair there is an order on which its
cheaper member loses. Use the rank-one matroid on that pair.

This proves the reduction by contraposition. The converse rate
bound is direct. Exact optimisation reports n/2 winners at cost
at most n A(N) in expectation. For the other bound use the
[ordinary game theorem](REPORT_GAME.md) at the same price. A fair
parallel pair in the universal class caps t at one. In a class with
only loops and coloops no test instance exists and the comparison
cost is zero.

## What makes this different from the earlier tests?

The [two-base partial reduction](../projections/PARTIAL_STEP.md)
transfers a linear **number** of certificates using large padded
pieces. Here the piece can be tiny. Even an arbitrarily small
positive gain in (1) suffices because the reduction spends zero
comparisons before playing. The ordinary game handles repetition
and prediction repair. The [four-reference test](FOUR_REFERENCES.md)
allows both polarities in one report and controls the deficits of
hidden prefixes. We do not get that prefix promise here.

For a prospective counterexample the [finite LP](REPORT_GAME.md#a-finite-lower-bound-certificate)
uses just max(0,u−31v) per label at a stopping state, where u and
v are its winning and losing masses. The structural conditions can
be imposed when looking for smallest witnesses. Support conditions
alone are weak, since very rare orders count in them.

[Lean](../../LinearMatroid/StrictGame.lean) formalises the rank and
greedy argument assuming the no-smaller-lifting-minor rule, including
the trimming step. The minimum-instance choice, game transfer and
use of the earlier minimax and repair theorem are written arguments.
