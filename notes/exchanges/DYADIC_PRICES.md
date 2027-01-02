# How much can one reversed comparison have to pay?

[Noisy binary shuffles](../packets/WINDOW_BATCH.md) give a sharp one-batch separation using independent swaps within each scale.

Allow the [posterior prediction lists](POSTERIOR_ROWS.md) to depend
on the **entire input order**. Even then, bounding each comparison's
contribution by a constant fails. On one family of simple connected
binary matroids the necessary cap for linear budgets is Θ(log n).
The orders on the promise are extremely easy to distinguish.

The same example settles a simpler question for arbitrary matroids.
Fix one order p. Put nonnegative prices on comparisons so that the
price of all comparisons reversed by any q is at least the number
of winners lost. The worst-case minimum total price is **Θ(n log n)**,
even allowing additive slack n/10. Unit prices on a subset suffice
for the upper bound.

## A universal list for one order

Write D(p,q) = |G(p) − G(q)| for greedy bases in cheap-first order.
Use a balanced binary search tree on p. At each node compare the
pivot with every other label in its subtree. The list size is at
most n⌈log₂ n⌉.

The [exchange matching](EXCHANGE_COVER.md) gives D(p,q) disjoint
inversions. For each take the lowest common ancestor of its endpoints.
If this pivot is an endpoint, the comparison itself is reversed.
Otherwise it lies strictly between them in p and at least one of
the two comparisons to it must reverse. Charge one such comparison.
Different nodes own disjoint tests. At one node each charge uses a
nonpivot endpoint of the matching edge, hence no test is reused.

Consequently, for *any* collection of rival orders with disjoint
inversion sets relative to p, the sum of the distances is O(n log n).
This also holds with fractional multiplicities packing every test
to load at most one.

## Simultaneously sensitive at every scale

Let N = 2^h, h ≥ 1, and n = 2N+1. Use independent binary coordinate
vectors e₀,…,e_N. Give the matroid the following columns in order p.

    z = e₀,   then xᵢ, yᵢ for i = 1,…,N,
    xᵢ = eᵢ,   yᵢ = e₀ + eᵢ + Σ_{j ≥ 0, 2^j < i} e_{i−2^j}.

The columns are distinct and nonzero. Each fundamental circuit
at yᵢ contains z and xᵢ, giving connectivity. In p greedy takes
z and every x.

For each s = 1,2,4,…,N/2 form qₛ by splitting the index sequence
into consecutive blocks of 2s and swapping the two halves of
each block. Keep each pair xᵢ,yᵢ together in its original order.
The reversed comparisons Eₛ are exactly the crossings between the
two halves of the same block. They are disjoint across scales,
since two indices have a unique smallest common dyadic block.

**Greedy takes both columns of every right-half pair and neither
column of any left-half pair.** After z and b complete indices,
coordinates 0 through b are spanned, as is clear from the x columns.
For b+s < i ≤ b+2s the earliest surviving nonzero coordinate of
yᵢ is i−s. Larger power-of-two shifts land at or before b and
smaller ones land strictly later than i−s. These left-half pivots
are distinct. The right-half x columns supply all remaining pivots.
Thus the first 2s columns visited in the block form a basis modulo
the prefix and the rest add nothing.

In particular D(p,qₛ) = N/2 at **all h scales**. For distinct
s,t the right-half tests are different bits of the zero-based
index, so D(qₛ,qₜ) = N/2 as well. This proves the matching lower
bound for the one-order price question by summing over Eₛ. Even
after slack n/10 each scale requires at least n/10.

## Consequences for simultaneous lists

Use just these h+1 orders, before any preparation. Suppose both
fractional lists have mass at most Cn, C ≥ 1. Allow slack n/10.
On each comparison the contribution is at most the product of
the two weights and also at most L. The lists can vary arbitrarily
between orders. Fix u on p and write vₛ for the opposite list on qₛ.
Either assignment of the roles works. For a = 1/(20C),

    min(uₑ vₛₑ, L) ≤ a vₛₑ + (L/a) uₑ.

Use the first term when uₑ ≤ a and the second otherwise. On Eₛ
the first term sums to at most n/20. We need at least n/10 in
total, so summing the remainder over the disjoint Eₛ gives

    hn/20 ≤ 20CL Σₑ uₑ ≤ 20 C² L n,
    L ≥ h/(400 C²).

In fact some scale needs at least n/20 from contributions where
the opposite weight is at least h/(20C), by taking a scale with
u-mass at most Cn/h. The same reasoning applies with roles reversed.

## The sorted row criterion fails even with unbounded prices

Take p as the **prediction** and the qₛ as possible truths. For
every [signed row](POSTERIOR_ROWS.md) having any false test on p,
put its entire capacity cᵢ(p) on its first false comparison. If
a true record forecasts any test false on p, the first false
test must also be true on that record's input by row monotonicity.
So every row certificate implies a one-order price list of no
greater mass. This uses only the common sortedness promise and
holds even with arbitrarily many rows, forecasts and records.

Thus the total capacity at p must be Ω(n log n), **even with
input-dependent capacities**. Equivalently each row can pay on
at most one scale, since its first false comparison reverses at
most once. The simple reduction works on any family of orders.
Conversely with unrestricted records and forecasts, ordinary
comparison prices can always use singleton rows in both directions,
forecasting the actual directions and pricing the opposite ones.

Taking p as truth instead, each of its nonblank forecasts names
a comparison false on at most one scale. So with Cn forecasts,
individual capacities capped at L require L ≥ h/(10C) as well.

## The fractional product escapes, tightly

Select ⌈N/h⌉ tests from each Eₛ (there are 2Ns available).
Give both vectors unit weight on the selected tests and zero
elsewhere, raising the weights on the order's own scale to h
for qₛ. Each vector has mass O(n). Every distinct pair of orders
disagrees on at least one of their special scales, paying at
least N with individual contributions at most h. Thus the
fractional product condition with linear budgets really is
more flexible here than the sorted row bound.

The distinction concerns a simultaneous representation before
preparation. One comparison from each Eₛ identifies the order
under the promise in h comparisons. Nothing here proves a
superlinear optimisation lower bound, or rules out choosing
representations for priors with only average budget constraints.

## Checks

[DyadicPrices.lean](../../LinearMatroid/DyadicPrices.lean) checks
the pivot calculation and the unique coordinate witness for every
nonempty subset of the proposed block basis, rational capped-product
accounting, and the implication from a row violation to a reversed
boundary comparison. The construction of orders, matching argument,
and the applications of the inequalities are written proofs.
[Independent elimination](../../scripts/check_dyadic_prices.py)
checks the bases, distances, disjoint inversions and upper bound
through h = 8.
