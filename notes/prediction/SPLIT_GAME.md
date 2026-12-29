# Decide linearity by splitting without reporting any memberships

[Flag paths](FLAG_PATHS.md) give a sufficient condition using two layouts of the errors.

There is a version of the [report game](REPORT_GAME.md) where the
algorithm only **groups labels**. The [charge for exposing pieces](CAP_RECORD.md)
suggests the right reward. A single test works at any chosen block
size b, even with every child required to have at least b labels.

Fix a nonempty minor-closed class, including possibly all matroids.
Use strict orders, free structural work and weight comparisons.
Let A(N) be the worst optimal Las Vegas comparison rate per label
through size N. Choose integers 1 ≤ b and 2b < N.

## Play a round

Given an instance on 2b < n ≤ N labels and any prior on its order,
compare adaptively, then give an **ordered partition** into k blocks,
each of size at least b. One block means abstention. Within each
block leave the real order unchanged and concatenate the blocks.
Write e for the number of membership bits changed by running greedy
on this new order instead of the true one. You never have to compute
either answer, learn e or identify any of the errors.

With c comparisons and price t > 0, win if

    E[b(k−1) − 16e − tc] > 0.                                (1)

For a binary split putting X first, e is exactly twice the rank
deficit r(X) − |G ∩ X| by the [exterior identities](FOUR_REFERENCES.md#guess-one-thing-and-contract-another).
Thus even a single bipartition with expected deficit below b/32
by a fixed fraction of b, costing O(b) comparisons, suffices for
that instance. With several cuts we pay only the final disagreement.
For example, errors introduced by intermediate changes of order
can cancel.

Let T(N,b) be the supremum of prices at which all these games are
winnable, with 1/∞ = 0. Then, with absolute constants,

    1 + A(N) = Θ(1 + A(2b) + 1/T(N,b)).                      (2)

In particular, one fixed b and a uniform positive price suffice
for linearity. Conversely a linear solver lets us win at a uniform
positive price **simultaneously for every b**. When A(N) diverges
and A(2b) = o(A(N)), there must be priors defeating the split game
at prices of order 1/A(N).

## From a solver to a split

Solve exactly and list winners before losers, breaking ties within
each group by public ID. Make floor(n/b) consecutive blocks of size
b and append the remainder to the last block. Restore the actual
order inside each block. Every winner preceding a particular loser
in the true order still precedes it, since the winner's block is
no later. Thus that loser is still spanned by earlier labels.
All losers stay out, hence e = 0. With k ≥ 2 and n < (k+1)b
we have b(k−1) ≥ n/3. A price below 1/(3(1+A(N))) works.

## From a split to a solver

For each matroid, finite minimax gives one randomised round with
positive expected gain on **each order**. Indeed deterministic
rounds suffice against each prior by averaging. Prune repeated
comparisons, leaving finitely many rounds. The maximum expected
gain is continuous in the prior and has a strictly positive minimum
on the simplex. Rational approximation of the mixing probabilities
can preserve strictness.

Repeat independently on abstention. For each fixed order the
success probability p is positive since abstention earns at most
zero. The final partition has the successful conditional law and
expected total comparison cost is E c / p, even if cost and success
are correlated. Dividing (1) by p leaves the same strict inequality
for the successful split including all attempts. No uniform bound
on the number of attempts is needed.

Now predict the whole mask. Solve each block recursively on its
restriction after contracting all preceding blocks. These minors
belong to the class, and their exact answers concatenate to the
greedy answer in the new order. At size at most 2b solve exactly.
Use the potential

    Φ(m) = m − min(m,b).

Every successful split reduces total potential by exactly b(k−1).
Every child is strictly smaller. Conditional on the parent outcome
the child bounds apply on each fixed order with fresh coins.
By the triangle inequality, parent errors are at most e plus the
child errors. Induction gives

    16 E[final wrong bits] + t E[comparisons above leaves] ≤ Φ(n).

The leaves cost at most n A(2b) expected comparisons in total.
Use the resulting predictor afresh on every minor with
[square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
at rate 1/4. Expected child size totals at most n/2 + 6n/16 = 7n/8.
All recursive calls remain in the class. Thus the exact solver
costs O(n(1+A(2b)+1/t)) in expectation on every order. Taking
the supremum proves (2).

## More freedom

One may allow arbitrarily small parts by paying
Σ min(mᵢ,b) − min(n,b) instead of b(k−1). More generally use
any potential 0 ≤ Φ(M) ≤ |M|, paying its drop to the children.
The sufficient direction works verbatim when abstention leaves
the problem unchanged and other outcomes strictly reduce sizes.
For necessity one still needs enough reward on an exact solution.

The [Lean accounting](../../LinearMatroid/SplitGame.lean) checks
conditioning on retries, accumulation under disjoint calls and
random mixtures, the repair budget, the block reward and preservation of all greedy
bits when winners receive weakly earlier block numbers than losers.
The minimax argument and algorithm composition are written proofs.
