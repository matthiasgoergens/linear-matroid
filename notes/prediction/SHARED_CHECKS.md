# Share the membership checks across every prediction

[Climbing price intervals](WINDOW_LIST.md) removes the double logarithm under a local covering condition, even with a linear number of errors.

Let G be the minimum basis in a strict order on n ≥ 2 labels. Write
D for Hamming distance. A prediction can be any mask, including an
infeasible one. Only comparisons cost anything.

## Selecting one of L proposed answers

For 0 < ε,δ < 1, choose a mask with error at most

    min_i D(Z_i,G) + εn

with probability at least 1−δ on **each** input, using at most

    O(n log₂(2 + min(n, ε⁻² ln(2L/δ))))                       (1)

comparisons. The masks may depend on an earlier transcript. No prior
or promise of a good answer is needed.

Draw s = ceil(2 ε⁻² ln(2L/δ)) independent uniform labels with
replacement, after fixing the list. Sort the m distinct draws and
locate every label among them by binary search. This costs
O(m log(2m) + n log(2m)) comparisons. For each probe y we now know
the entire set of cheaper labels, so its exact membership is a free
rank increment. Indeed, label x with b probes cheaper than itself
precedes probe i (zero based) iff b ≤ i and x differs from that probe.

Score each mask by its mismatch fraction on the draws, counting
multiplicity. With probability at least 1−δ all scores are within ε/2
of their true error fractions by Hoeffding and a union bound. Choose
any empirical minimiser. The scores can be arbitrarily dependent.
The only random independence used here is across draws for a fixed
mask.

For instance, to amplify a predictor costing C expected comparisons
that gets within 10% with probability at least p on a fixed input,
run ceil(ln(20)/p) independent copies and use ε = δ = 0.05.
With probability at least 0.9 the result is within 15%, at cost

    O(C/p + n log₂(2 + ln(1/p)))

in expectation. These parameters require a lower bound p, and the
claim holds on every order satisfying that bound. In particular the
cost of checking all the attempts grows doubly logarithmically in
their number.

## An exact bound even when every single prediction is unlikely

Write P as in [cluster repair](CLUSTER_TEST.md). Suppose μ is a
public distribution on masks and b_k = μ{Z : D(Z,G) ≤ k}. A single
Las Vegas algorithm, without the masses b_k or any target accuracy,
costs in expectation on each input at most

    O(min_k [ n log₂(2 + P² ln(2/b_k)) + P k ]).              (2)

Use k with b_k > 0. For example a list of L masks containing a mask
within k errors gives O(n(1 + log P + log log(2L)) + Pk), using
base two logs. The [anchor method](ANCHOR_BALLOT.md) is preferable
for sufficiently short lists and small errors. [Fractional probes](FRACTIONAL_PROBES.md)
handle much longer lists for fixed accuracy when the input error is
small enough. Here we allow arbitrary error and pay for it in repair.

For budgets T = n, 2n, 4n, … draw L = 2^(2^floor(T/n)) masks
independently from μ. Run (1) with ε = 1/P and δ = 1/20. This costs
O(T + n log(2P)). To avoid paying the second term repeatedly start
instead at T = n ceil(log₂(2P)) and double from there. It is also
fine to enumerate the finite support whenever L exceeds its size.
Give [exact repair](../repair/ROOT_REPAIR.md) a large constant times
T comparisons and return only on completion.

For any k in (2), once T exceeds a sufficiently large absolute
constant times its bracket, L b_k ≥ ln 20. The probability of no
near draw is then at most 1/20. Except with another probability
1/20, the chosen prediction has at most k+n/P errors on a hit.
Conditional on this, expected repair cost is O(n+Pk) and the cap
can ensure timeout probability at most 1/10. Thus attempt failure
is below 1/4 with fresh coins even after any earlier failures.
Summing the doubling schedule proves (2). The computation between
comparisons can be enormous.

## Advice on the local record distribution

Consider the [hard prior](LOCAL_RECORD.md) at ceiling N with price
a = Θ(1/R(N)), where R(N) is the largest optimal worst-input expected
comparison cost per label through N. Let an arbitrary adaptive tree
spend C expected comparisons and **then** output L ≥ 1 masks. L can
depend on the transcript. For every fixed γ < 0.1735,

    Pr[min_i D(Z_i,G) ≤ γn]
      = O_γ(a (1 + C/n + E log₂(2 + ln L))).                  (3)

Choose any fixed γ' strictly between γ and 0.1735. Use (1) with
ε = γ'−γ and δ = 1/4. Conditional on each hitting input and list,
the output has at most γ'n mistakes with probability at least 3/4.
Apply the [rare success test](CLUSTER_TEST.md) at γ' to this one
prediction, charging the mean cost of (1). There is no additive
failure term in (3).

Consequently, if R(N) diverges, a linear comparison budget with
constant hit probability at 10% error requires L ≥ exp(exp(Ω(R(N))))
for a fixed list cap. Equivalently an adviser choosing a prediction
**after** the comparison phase needs Ω(exp(c R(N))) bits for some
c > 0. The same conclusion holds for the mean length of a variable
length advice string by truncation at a constant multiple of its
mean, preserving half the hit probability. Enumerate every string
up to the cap, including a fallback mask for unused strings. Advice
that changes which comparisons get made is outside this statement.
This is conditional on a growing rate and supplies no evidence by
itself that the rate grows.

[Lean](../../LinearMatroid/SharedChecks.lean) proves the slot query
tree bound after sorting (at most nh for m < 2^h) and the empirical
minimiser inequality. The concentration, amplification and exact
repair arguments are written proofs.
