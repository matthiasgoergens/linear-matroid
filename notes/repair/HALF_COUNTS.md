# A single approximate halving would suffice

[All-or-nothing keys](BINARY_ROWS.md) allow adaptive row solves with one occurrence per key when the rows agree, with a quantitative extension to small disagreement.

[A minor alone](../lower-bounds/MINOR_HALF.md) can fail even with arbitrary decoding of its complete optimum. Changing the presentation can suffice.

[Coupled rounding](TIGHT_WALK.md) gives inputwise halving when the tight constraints have small rank, even on nondistributive lattices.

[Extreme extensions](EXTREME_EXTENSION.md) reduce the vanishing-error question to extreme rays of the polymatroid cone.

[Parity drift](../lower-bounds/PARITY_DRIFT.md) rules out rounding the entire rank with submodular corrections before and after division, even on edge coverage.

[Cyclic-flat rounding](FLAT_SCALE.md) gives a single helper of error O(m) at bounded height. [Column recombination](REGROUP_CAPS.md) escapes the fixed-sample obstruction.

The [aggregate obstruction](../lower-bounds/AGGREGATE_GRID.md) forces
superlinear rounding loss in the number of keys. We can afford
much more loss. Even a small **fixed fraction of the labels** works.
We need only the scale two, and the errors may have either sign.

There are v labels on m keys with multiplicities aᵢ ≥ 1. Write
F(S) for the rank of all labels with keys in S, and Δ for greedy
increments in the unknown order. Only key comparisons cost anything.
We count separately total input volume to an ordinary exact matroid
solver. Calls may be on new matroids.

## The question

Does some absolute X have the following property? Whenever v ≥ Xm,
for **each prior** on key orders there is an integer submodular g on
the keys with

    𝔼 ‖ΔF − 2Δg‖₁ ≤ v/65536.                                 (1)

The choice may use the prior, but never the realised order. No
monotonicity, normalisation or bound on the size of g is required.
One may instead ask for o(v) as v/m tends to infinity. Section
[below](#cases-where-halving-works) gives examples. The universal
question is open.

**Consequence.** A positive answer gives an exact Las Vegas
reduction on every order with O(√(mv)) extra comparisons and
O(√(mv)) ordinary solver volume. It would prove the converse in
[key windows](../boundaries/KEY_WINDOW.md), so that an ordinary
linear solver and the square-root repeated-key bound would be
equivalent. The reduction alone does not supply the ordinary solver.

More generally, g can be replaced by **any** helper matroid of at
most (v+m)/2 occurrences on the same keys, with any rule predicting
the m counts from its entire canonical basis. Require the same
prior-averaged absolute error. This permits nonlinear decoding.
For example a [whole-vector interval](GRID_RANK.md#decode-with-the-entire-answer)
of total width at most v/65536 suffices. Concentrating the errors in
a few large coordinates is also fine. All helper tasks are exact.

## Clip the function before seeing its answer

Take uᵢ = ⌈aᵢ/2⌉. Replace g first by h and then by j, where

    h(S) = min_{A ⊆ S} g(A) + u(S−A),
    j(S) = min_{A ⊇ S} h(A).

Both are integer submodular. The joint feasible pairs are closed
under meet and join and the upper penalty on that domain is modular.
Normalise at the end. The new j has all marginals in [0,uᵢ].
For **each order separately**, and even for an arbitrary vector
c in the box [0,2u],

    ‖2Δj − c‖₁ ≤ ‖2Δh − c‖₁ ≤ ‖2Δg − c‖₁.                     (2)

Indeed, at any step the old marginal a and upper-capped marginal b
satisfy min(a,uᵢ) ≤ b ≤ uᵢ. Try the old prefix minimiser without
adding i for the upper bound. For the lower bound the new minimiser
either pays the cap or includes i, paying its g marginal at a
subset of the old prefix. Thus

    |2b−cᵢ| − |2a−cᵢ| ≤ 2(b−a).

This is equality for a > uᵢ and otherwise follows by the triangle
inequality. Sum along the order. At the empty set h equals g and
at the full set h ≤ g, so the total right side is nonpositive.

For the second step write a for the h marginal and b for the j
marginal. Then 0 ≤ b ≤ max(a,0). Feasible sets shrink. The old
minimiser can already contain i or else we add it at a superset
of the old prefix. Now the loss increase is at most 2(a−b).
At the full set j equals h and at the empty set j ≤ h. This
proves (2). Individual errors can increase. The point is that
redistribution never raises the sum, without requiring control on
orders outside the prior.

Use [symmetric copies](COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
to realise j on at most Σuᵢ ≤ (v+m)/2 copies. Double its answer
and clip to [0,aᵢ]. By (2) this gives the claimed small helper.
Only finitely many normalised functions remain. Thus finite minimax
applied to (1) gives **one distribution of helpers** with the same
expected error on every order. The same argument applies to arbitrary
decoders after clipping each prediction and using unbiased rounding
to adjacent integers. Absolute loss against an integer target is
affine between adjacent integers. Unweighted search can solve the finite game.

## Why a constant error fraction works

Increase X to at least 32. Charge potential Φ = √(mv) to a call.
Below density X send the task to the ordinary solver at volume
v ≤ √X Φ. Otherwise solve the sampled helper recursively. This
costs child potential at most √(33/64) Φ < 0.73 Φ.

Use the predicted counts as winning prefix lengths in the symmetric
copy matroid of F, using aᵢ copies including surplus copies. The
number k of wrong bits equals the count error. Run one
[repair square](SQUARE_REPAIR.md#four-corners) at p = 1/256, solving
its four children recursively on their inherited keys. Conditional
on the prediction the expected total child volume is at most

    2pv + 2k/p = v/128 + 512k.

Averaging gives at most v/64. The repair children use at most m
keys each. Cauchy–Schwarz and Jensen give expected sum of potentials
at most √(4m v/64) = Φ/4. The five calls together cost less than
0.98 Φ. The filters cost expected O(m log₂(2+v/m)) = O(Φ) extra
comparisons by [batched maxima](../../THEORY.md#verification-and-sampling).
Equal-key ties are public. At the end
[decode by counts](COUNT_REPAIR.md#from-counts-to-answers).

These estimates apply conditional on the mathematical answers of
earlier subcalls, with independent fresh coins. Equivalently generate
the tree with exact answers supplied for analysis. Its expected total
potential is finite. Hence it is finite almost surely since nonempty
calls cost at least one. Induction then proves exactness even for
bad individual forecasts.

## One percent gives a power saving

With error at most v/100 take p = 1/10. Total expected repair volume
is at most 0.4v. Use potential m^(1−α) v^α for 0 < α < 1.
By concavity the combined expected child ratio is at most

    (33/64)^α + 4^(1−α) (0.4)^α.

At α = 1 this is strictly below one, hence also for some fixed
α < 1. The filter cost still fits. More generally if the error is
o(v) at high density, **every fixed α > 0** up to one works. Choose
p small enough first, then increase the density threshold until
2p + 2𝔼k/(pv) is sufficiently small. The overhead constants may
depend on α.

## What would then suffice on ordinary inputs?

Suppose (1) holds. It would suffice to make the following preparation
on **ordinary** inputs alone. For arbitrarily small fixed γ > 0,
spend expected Oγ(n) comparisons replacing the n keys by at most γn
proxy keys, with expected Hamming distance of at most n/32 between
the true and proxy optima. Assume this for sufficiently large n,
using original keys and public tie breaks or sentinels as proxies.
There is no accuracy requirement as γ tends to zero beyond that
same constant error fraction.

Indeed the reduction above solves the proxy exactly at expected
ordinary volume at most C√γ n, with C independent of γ. Choose
γ so this is at most n/8. Repair the forecast on the real order
using one square with p = 1/4. Even the crude size bound gives
n/2 + 8n/32 = 3n/4. Recurse as ordinary tasks on the resulting
calls and on the reduction's ordinary leaves. Their total expected
size is at most 7n/8 and all local overhead is linear. This closes
the recursion. The same argument with γ^(1−α) works for the
one-percent hypothesis. Compare the [signed fit criterion](../batches/SIGNED_SKETCH.md#a-criterion-for-the-general-problem).
This separates two open tasks. Preparation only needs ordinary
inputs, while the dense rounding problem involves no comparison
algorithm at all.

## Cases where halving works

* If every legal marginal is already even, divide by two. A bounded
  real modular correction is harmless at high density since rounding
  half its coefficients costs at most m total error.
* For the [projected rank presentations](RANK_LADDER.md), L = o(v)
  suffices by rounding down at scale two. In fact only the odd
  coefficients cost anything.
* For sums of ordinary rank terms of total rank O(v), toss an
  independent fair coin per term and sum the retained terms.
  The expected total squared error of the doubled counts is at most
  the total rank. Cauchy–Schwarz gives O(√(mv)) absolute error.
  [One fixed rounding](UNIFORM_HALF.md) also works simultaneously
  on all orders for bounded-rank terms, even inside larger projections.

These are instances of the approximation property. To invoke the
full recursive theorem the property must hold at every dense call,
including the repair minors and the new helper instances. We have
no such universal rounding proof.

[Lean](../../LinearMatroid/HalfCounts.lean) verifies the local clipping
bounds, both loss inequalities, their sums on a path, the half-size estimate and repair volume
arithmetic. The minimisation, minimax and recursion are written proofs.
