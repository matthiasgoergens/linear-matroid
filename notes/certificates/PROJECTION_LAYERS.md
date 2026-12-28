# Even a linear number of released rows can be too few

[The third clock](THIRD_CLOCK.md) gives an additive majority margin
of exp(−d/2) per row of improving degree d. A binary tree construction
forces exponential loss for this margin in both orientations.

Fix a reference basis. Suspend any set H of outsiders. Release up
to t rows by contracting all the other basis elements, and find
the cheapest basis on the released rows and unsuspended outsiders.
Let U(H) be the **union over every such release**. Consider the
score |U(H)| − 12|H|, allowing the best H in hindsight.

[The tree construction](PROJECTION_TREE.md) limits what this can
achieve when t is fixed. Here t can be a positive fraction of the
ground set for each fixed degree parameter. The fraction depends on
that parameter. The new idea is to allow rank failures on small
projections but bound **which coordinates they expose in total**.

## Result

For every integer h ≥ 1 and arbitrarily large q, put

    D = 2^18 (h+1),    N = (2^(h+1)−1)q,    t = q/(100D).

Take q a sufficiently large multiple of 1600D(h+1). There is a
self-dual binary matroid on n = 2N labels presented as two disjoint
bases, and one strict order, with the following properties. They hold
both at the first basis and at its complement in the reversed dual.

* At least half the N rows have at most d = 18D(h+1) cheaper
  exchange partners.
* For **every** H, |U(H)| ≤ 3q/2 + 12|H|.

Thus even at t/n of order 2^(−h)/h, the largest score as a fraction
of N is O(2^(−h)). This rules out a polynomial fraction in 1/d for
this strategy, even with all projections up to any polynomial in d.
For example, taking q of order 2^(2h) gives t of order
n^(2/3)/log n. Taking q much larger permits t ≥ n^(1−ε) for
any fixed ε > 0 while d still tends to infinity.

The bound also holds for the union over different suspensions,
charging their union once. The proof uses the same union of deleted
columns throughout. As in the tree example, the reference matters:
the entire other basis is the answer. This is a limitation on
[extending two-choice nominations](SECOND_CHOICE.md), not a lower
bound on optimisation. In particular it leaves open using the
comparison information to change basis or paying a smaller, more
local restoration cost.

## An accounting rule for arbitrary binary matrices

In [I | A] give the outside columns of A priority by layers 0 to h,
then all identity columns. Within a layer use any strict order.
A release of S simply restricts the vectors to coordinates S.

For layer i consider all nonempty sets of at most t rows whose
binary sum vanishes on every live (unsuspended) column of that
layer. Let Rᵢ be their union.

1. Every winner in layer i+1 touches Rᵢ, meaning its column has a
   one there. Indeed, in its projection the column is outside the
   span of the live layer i columns. A linear functional killing
   that span but taking value one on the column exists by basis
   extension. Its support is one of the sets defining Rᵢ. The same
   proof puts every winning identity coordinate in Rₕ.
2. In **any partial union** T of the sets defining Rᵢ, every layer i
   column touching T exactly once must be suspended. A constituent
   containing that one row would otherwise have odd sum there.

The second observation lets us stop accumulating supports before
they become too large for expansion. We never assume their union
is itself an annihilator.

## Sparse layers

Partition the indices into levels of sizes qᵢ = 2^i q. Column
layer i uses the indices of level i. For a row x at level j define

    wᵢ(x) = D max(1, qᵢ/qⱼ),    wᵢ(T) = Σ_{x in T} wᵢ(x),
    f = q/(16(h+1)).

Choose q large enough that D 2^h ≤ f. Each set of at most t rows
has wᵢ ≤ qᵢ/100, since each summand is at most D qᵢ/q.

We will construct a symmetric invertible binary A with at most
9D(h+1)N ones and the following properties for all i and all T
with f ≤ w = wᵢ(T) ≤ 2qᵢ/5.

* At least w/2 columns of layer i touch T exactly once.
* At most 4w columns of the next layer touch T. After layer h
  use the identity columns as the next layer.

Write b for the number suspended in layer i. If 6b ≥ qᵢ, the
entire next layer has at most 2qᵢ ≤ 12b labels, including at the
last step since N < 2qₕ. Otherwise accumulate the supports defining
Rᵢ one at a time. The current weight stays at most max(f,2b).
Indeed one step from this bound reaches at most qᵢ/3 + qᵢ/100,
within the cap. At weight at least f, the single touches must all
be suspended, forcing weight at most 2b again.

If the final weight is below f, pad with arbitrary rows until
reaching f. There are enough rows and each weighs at most f. The
padded weight is at most 2f, still within the cap. Thus at most
4 max(2f,2b) next-layer labels can win in the small suspension
case. In all cases charge 12b + 8f. Add q for the first layer
and sum to get the stated bound. For several suspension sets use
their union: each individual annihilator still qualifies.

## Existence

For each unordered pair of distinct indices at levels i,j set
the symmetric entries to one independently across pairs with
probability D/min(qᵢ,qⱼ). Leave the diagonal free. For a fixed
T as above inspect just columns of layer i whose indices are
outside T. These columns are independent on T even under symmetry.
In each the sum of hit probabilities is w/qᵢ. The probability of
exactly one hit is at least

    (w/qᵢ)(1 − w/qᵢ),

by summing the disjoint choices of that hit and using the union
bound for the rest. As |T| ≤ w/D, the expected single touches
outside T are at least 0.59w. The probability of fewer than w/2
is at most exp(−w/200). For example apply Markov to exp(−X/6)
for this sum X of independent indicators, using
1−exp(−1/6) ≥ 1/6−1/72.

For the next layer count touched columns outside T. Their mean
is at most wᵢ₊₁(T) ≤ 2w. The probability of more than 3w is
at most exp(−w/200), by applying Markov to (3/2)^X. Columns
indexed inside T add at most |T| ≤ w, whatever the diagonal.
Identity columns satisfy the bound automatically.

For size s = |T| we have s ≥ f/(D 2^h), hence

    ln(eN/s) ≤ ln(32 e D (h+1) 4^h) ≤ 30(h+1).

There are at most (eN/s)^s choices and w ≥ Ds. Thus the probability
of either failure anywhere is bounded by

    2(h+1) Σ_{s≥1} exp((30(h+1) − D/200)s) < 1/4.

The lower weight cutoff is important here. It removes any log q
in the degree bound. The expected number of off-diagonal ones
is at most 2D(h+1)N by charging pairs to the endpoint of higher
level, counting both entries. With probability at least 3/4 this
is at most 8D(h+1)N. Both requirements can therefore hold together.

Set the diagonal to make A invertible, successively choosing each
bit to keep the leading principal determinant one. Its coefficient
is the preceding determinant. Neither expansion estimate used
a diagonal bit. The total number of ones gives the claimed degree
bound on at least half the rows. In the dual, with outsiders as
the reference, the matrix becomes [I | Aᵀ]. Order the original
identities by **decreasing** level, so reversed dual outsider
layers run in increasing order again. Symmetry gives both claims.

## Verification scope

[ProjectionLayers.lean](../../LinearMatroid/ProjectionLayers.lean)
proves the support union rule, the touch implication from a
separating support, the induction keeping the union below the cap
and the layer charge. The separating functional, random matrix
construction and summation are written arguments.
[The checker](../../scripts/check_projection_layers.py) enumerates all binary
3-by-3 matrices, ordered consecutive layer splits, suspensions and
positive release limits up to three, plus larger random cases.
It checks the support and union bounds directly, without assuming
the asymptotic expansion conditions.
