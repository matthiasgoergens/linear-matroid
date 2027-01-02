# How many suspended labels could win together?

[Complementary pools](../sampling/SEED_POOL.md) transfer a common suspension to a safe auxiliary matroid. On the original targets this works with a representation and can fail without one.

[Hidden deletions](../lower-bounds/HIDDEN_PEEL.md) let even losers count towards the
short-proof target. Each label may have its own unknown bounded set
of blockers. Repeated searches recover progress despite shared blockers.

[Majority in a contraction](MAJORITY_CORE.md) gives a sufficient
condition for expected linear comparisons. In the smaller orientation
find a list covering the projected winners with more winners than
surplus candidates by a linear margin.

Take an arbitrary matroid in the comparison model. Suppose we have
already made some comparisons P. We minimise in a strict order. Write
G for the actual answer and put

    b(T) = max { |T ∩ G'| : G' is the greedy answer in an order extending P }.

This quantity costs no comparisons. We can enumerate the extensions.
It is monotone, subadditive and at most the rank. It can be much
smaller than rank even if **each label of T can still win**.

**Preparation theorem.** On each input of size n suppose we can
prepare P and O(n) complements of flats in expected O(n) comparisons.
The flats can come from unrelated bases. For each row (complement
of a flat) give credit to every x in the row for which

    b({y in the row : y cheaper than x}) ≤ d.

Take the union of the credited labels. If its expected size is at
least δn for absolute constants d and δ > 0, then arbitrary matroids
can be optimised exactly in expected linear comparisons. The preparation
may choose the dual with reversed order. The hypothesis is on all
instances, including recursive minors. No such general preparation
is known.

Only the rows and transcript are needed. The cheap sets in this
test can depend on the true order and differ from row to row. We
never even identify which targets earned credit. The conclusion
uses [noisy contraction and deletion](NOISY.md) on the current
instance directly. Both kinds of prediction are useful here.

## A source of cheap sets

Write D(y) for any known predecessors of y. For a seed set H suspend

    S(H) = {y : H ∪ D(y) spans y}.

Then **b(S(H)) ≤ r(H)**. Indeed, contract H and run greedy in any
compatible order. The r(E) − r(H) free winners are also original
winners, by diminishing returns. None can belong to S(H). Thus at
most r(H) original winners can belong to the suspension. This works
simultaneously for every H. Each row may even use a different hidden
seed set of rank at most d to account for its cheaper competitors.

For instance let one basis be e₀,…,eₘ and the other a copy of e₀
together with yᵢ = e₀ + eᵢ for 1 ≤ i ≤ m over the binary field.
Learn just eᵢ < yᵢ for i positive. The yᵢ have rank m. Each can
win by starting with its own pair. Yet their price is one by taking
H = {e₀}. Neither basis is sorted. This distinction already occurs
on two disjoint bases, where any ordinary rank-d set has at most
2d elements. In particular [ordinary flat suspension](FLAT_NOMINATION.md)
by itself cannot give unbounded row lengths on those inputs at fixed d.

## One deletion set covers every low-price set

Choose S maximising |S| − 97 b(S). Write s = |S| and b = b(S).
The empty competitor gives s ≥ 97b. For **every** T, comparison
with S ∪ T gives

    |T − S| ≤ 97 (b(S ∪ T) − b) ≤ 97 b(T).

Thus every credited label outside S has at most 97d cheaper
competitors left in its row, even though we chose S without seeing
their identities. This step uses only subadditivity. It works with
any nonnegative subadditive upper bound on the price vanishing at
the empty set. For example one can minimise the **sum of ranks**
of seeds whose suspensions together cover T, allowing any number
of seed sets and also ordinary singletons. Exhaustive search is fine.

## Getting paid for S

Predict all of S as losers, with at most b mistakes. Also prepare
winner predictions. Start with S deleted and do D = 97d+1 rounds.
Each round finds the distinct minima W of the remaining nonempty
rows by [shared set minima](../../THEORY.md#verification-and-sampling).
Save W and delete it before continuing. Write h for b plus the number
of earlier ordinary nominees, initially b.

Every nominee wins in the restriction to the remaining labels. Its
cheaper predecessors are contained in a flat excluding it. At most
h nominees can fail globally. In fact every surviving original winner
also wins in the restriction, and the rank did not increase. This
charges only the original winners among the deleted labels.

Choose the prediction with largest guaranteed score z among

    s − 96b                   for guessing S as losers,
    |W| − 96h                 for guessing one round as winners.

In particular z ≥ b. If g labels earned credit then g ≤ s + h_D − b,
since every one outside S has appeared within D rounds. Also

    h_{i+1} ≤ 97 h_i + z,      96 h_D + z ≤ 97^D (96b + z).

Consequently g ≤ (97 + 2·97^D) z. The expected score is a positive
constant times n. Trim to an independent set in the chosen polarity
as in [noisy prediction](NOISY.md#two-supplied-bases-suffice). This
loses at most one label per mistake and leaves the required score
with penalty 95. The noisy pass and exact repair now apply. This is
a comparison bound with very large constants.

## A second version without the price search

There is a useful adaptive test using only the rank oracle and P.
Start with H empty. In each round nominate the minima outside S(H),
then add just the distinct nominees to H. After D rounds let g count
all labels in S(H). Predict these as losers or predict one round
of nominees as winners. Use exactly the scores above with r(H) at
the time of the prediction in place of b or h. Since each round
increases r(H) by at most |W|, starting at zero, we get g ≤ 97^D z.

For a fixed row, any target x still outside the final suspension
had D distinct nominees cheaper than x, y₁,…,y_D, in increasing
weight order. Each yᵢ raises rank over

    D(yᵢ) ∪ {y₁,…,y_{i−1}}.

Indeed all earlier nominees are seeds. Thus the absence of such
a sequence suffices for coverage. The notation D(y) for known
predecessors is independent of the number D of rounds. Unlike the
price test this argument also allows new rows at every round.

## Scope

[ContextSuspend.lean](../../LinearMatroid/ContextSuspend.lean) proves the
contraction charge, restoration, monotonicity, escape test, residual
inequality and both score recurrences. The extremisation over orders,
coverage argument and recursive composition are written proofs.
Run `python3 -B scripts/check_context_suspend.py` for 12,120 small binary
and Vámos order/transcript cases and a rank-100 example. It uses
direct scans and checks smaller penalties too, so nonempty optimal
suspensions occur on small inputs.
