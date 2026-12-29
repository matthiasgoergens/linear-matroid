# A two-way test for the general linear-comparison question

[The winner-only test](STRICT_GAME.md) reduces the required family to strictly balanced instances by taking a smallest obstruction.

Use strict orders, free unweighted computation and worst-input
expected comparisons. Let A(N) be the best universal exact Las Vegas
rate per label through size N, maximised over matroids. Take N ≥ 2.

**Play one round.** You know a nonempty matroid (nonempty ground
set) and any prior on its weight orders. Compare adaptively, then
report in/out guesses for any subset of labels, possibly empty.
Let q count guesses, e mistakes against the minimum basis and c
comparisons. For a price t > 0, win if

    E[q − 32e − tc] > 0.

There is no minimum fraction to report, no uniform margin and no
requirement to discover which guesses were wrong. Different priors
may use completely different strategies.

**Theorem.** Let t_N be the supremum price at which every instance
through size N and every prior admits a win. Then

    1/A(N) ≤ t_N ≤ O(1/A(N)).

Thus a single absolute positive winning price would settle the
upper bound. To disprove it, exhibit losing priors for prices
tending to zero. The test is a simpler variant of the stronger
[local record](LOCAL_RECORD.md). It needs only the four-corner
repair and gives an explicit finite linear feasibility problem.

One can even ask for a single polarity per experiment, chosen
before making comparisons. Run the same experiment, retaining
only “in” reports or only “out” reports. At half the price their
two expected gains sum to the original gain, so one wins. Reversing
order and dualising converts “out” to “in”. This version fits
one-sided algorithms that sometimes decide to switch to the dual.

## Why winning suffices

Exact optimisation reports everything correctly, proving the first
inequality. Conversely fix a winning price. At every prior take a
deterministic winning experiment (average out the coins). Drop
unnecessary comparisons, and stop immediately at an empty report
if the branch has zero probability. At a positive-probability leaf
reporting nothing, continue on the same matroid with the conditional
prior. This recursion is finite. A winning tree with an empty leaf
must have asked an informative question before reaching it, after
pruning questions constant on the support. So the support shrinks.

Force each nonempty batch into the next minor by the
[batch rule](BATCH_SPILL.md). Continue with the induced conditional
order distribution on that minor. This step requires only the
guesses. Contract the “in” labels and delete the “out” labels. Each nonempty batch decreases
the ground set. On off-support paths complete the mask arbitrarily.
The whole strategy is a finite prediction tree. At each node where
a new round begins its conditional expected gain is positive.
Summing with reach probabilities gives

    32 E[total mistakes] + t E[total comparisons] ≤ n.

Here mistakes are relative to each current minor. Each local error
causes at most one additional error on surviving coordinates in
aggregate by batch forcing. The triangle inequality along the path
gives at most n/16 expected wrong bits against the original basis.

Apply finite minimax **to the joint loss** of final wrong bits
times 16 plus t times comparisons. Its expectation is at most n
on every prior for some strategy, hence a randomised tree attains
this bound on every order. Repeated queries can always be removed.
Now [four-corner repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
with fresh predictions at each call and p = 1/4 has expected child
volume at most n/2 + 6n/16 = 7n/8. Its total expected cost is
O((1+1/t)n). A fair rank-one pair forces t < 2 for a win, so this
is O(n/t). This proves the other inequality. The constant 32 keeps
the slack visible. Any fixed penalty above 24 works at this p.

## A finite lower-bound certificate

Fix a matroid and a rational t. Make one variable w per strict
order, nonnegative with sum one. States S are sets of orders
consistent with comparison transcripts, including the root Ω.
Write μ(S) for their total mass. For each label i let u and v
be the masses in S where i is in and out respectively. A report
of “in” contributes u−31v, “out” contributes v−31u. Hence the
best stopping payoff in unnormalised units is

    L(S) = Σ_i max(0, u−31v, v−31u).

Seek one number F(S) per state satisfying

    F(Ω) = 0,       F(S) ≥ L(S),
    F(S₀) + F(S₁) ≤ F(S) + t μ(S)

for every comparison splitting S into two nonempty sets. Linearise
the maximum with a variable per state and label dominating its
three arguments, bounding their sum by F(S).

Feasibility is **equivalent** to existence of a losing prior.
Induct up any comparison tree to bound its net payoff by F.
Conversely take F to be the optimal unnormalised net payoff at
each state. The state graph decreases in cardinality, so maxima
are attained. Empty reports guarantee nonnegativity. This proves
both directions, including states of zero mass. In particular a
certificate forces at least n/t expected comparisons for any exact
algorithm under that prior, just by reporting all n bits.

The LP can be enormous. A sequence of feasible certificates must
work at arbitrarily small t. One hard finite instance at one price
only bounds the constant. Equally, a win on the uniform prior or
on just the root of a favourite matroid family is insufficient.

[Lean](../../LinearMatroid/ReportGame.lean) proves soundness and
the converse for an attained value function on abstract comparison
trees, and checks the aggregate error and contraction inequalities.
The minimax and matroid algorithm composition above are written
proofs. [Sparse clocks](../prices/SPARSE_CLOCKS.md) are an example
of how one might win by finding enough predictable prices.
