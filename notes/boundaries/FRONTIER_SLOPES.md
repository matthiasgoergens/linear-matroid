# How many rank formulas must a frontier remember?

Let P be one comparison transcript. At any ideal I let F consist
of the available labels, those outside I with every predecessor
in I. On U ⊆ F write f(S) = r(I ∪ S) − r(I) for S ⊆ U.
A modular formula is a constant plus a sum of real coefficients
over the labels in S. Call it a majorant if it dominates f everywhere
on this cube.

Here are three sufficient conditions for **exact** minimum basis
on every extension of P. Each applies independently. All impose
their bounds uniformly over I and U, but may use different formulas
on each cube. The algorithms need only P and the matroid.

* If the minimum of k modular majorants has mean excess at most d on
  a uniformly random subset of U, the expected additional cost is
  **O(n log₂(2+d+log₂ k))** comparisons.
* More generally choose a majorant depending on the random subset.
  If its expected excess is ≤ d and the choice has at most h bits
  of entropy, the bound is **O(n log₂(2+d+h))**.
* Suppose the coefficient vectors of the available majorants lie
  in an affine space of dimension q. If at every subset some
  majorant has excess ≤ d, the bound is **O(n log₂(2+d+q))**.
  The number of formulas can be infinite.

For uniform two-sided error d shift every formula up by d and use
2d. Small *mean* two-sided error alone does not justify this step.
If one set of formulas works pointwise on F, restrict it by setting
all other indicators to zero. For a mean guarantee we need the test
on restrictions too.

We prove these bounds by controlling K, the largest number of
independent parallel pairs available together after one ideal.
[Frontier repair](FRONTIER_REPAIR.md) then costs expected
O(n log₂(2+K)). All structural work is free.

## An application to combining algorithms

Suppose r is the minimum of k matroid ranks, possibly with constant
offsets. Given their unordered optimum bases for the same order,
add the fundamental exchange comparisons of all the answers. This
is free since the answers imply these comparisons. Every resulting
ideal extends to a legal scan starting with that ideal, so on it
each rank is just the count of its own winners. Thus the first
bound applies with d = 0. In fact K ≤ log₂ k, as shown below.

This improves the dependence on k in the deterministic
[chain pivot reduction](CHAIN_PIVOTS.md) from O(kn) to expected
O(n log₂(2+log₂ k)) **additional** comparisons. Obtaining the k
answers is a separate cost. The same reasoning allows approximation
on the refined ideals. It also handles the infimum of arbitrary
affine combinations of q known winner counts with a common modular
offset, at cost O(n log₂(2+q+d)) under the pointwise hypothesis.
For an unattained infimum increase d by an arbitrarily small amount.

## The cost of a wrong bit

Take a witnessing U comprising K independent pairs (xᵢ,yᵢ).
Here f counts the pairs hit. For any majorant write aᵢ for its
coefficient on xᵢ. When a pair is absent, inserting just xᵢ reduces
the excess by 1−aᵢ. When both are present, removing just xᵢ reduces
it by aᵢ. Make all profitable such changes simultaneously.
The gains add because the pairs are independent, and the resulting
excess is nonnegative. Thus the original excess pays at least

    ∑ over empty pairs max(0,1−aᵢ) + ∑ over full pairs max(0,aᵢ).

In particular an exact formula on a union of whole pairs tells us
which pairs were full by testing aᵢ < 1/2. There are 2^K such unions.

## Entropy on an ordinary random subset

Let T mark the pairs with equal inclusion bits. Given T, the word
W of full versus empty bits there is uniform, so H(W | T) = K/2.
Write J for the chosen formula. Conditional on J,T let pᵢ be the
probability of a full pair for i in T. Its expected contribution
to the displayed bill is at least min(pᵢ,1−pᵢ), even for arbitrary
real coefficients. The expected sum of these minima is at most d.

By subadditivity H(W | J,T) is at most the expected sum of binary
entropies H₂(pᵢ). For 0 ≤ z ≤ 1/2 the tangent at 1/4 gives

    H₂(z) ≤ log₂(4/3) + z log₂ 3.

Consequently

    K/2 ≤ H(J) + H(W | J,T)
        ≤ h + (K/2) log₂(4/3) + d log₂ 3.

This proves K = O(h+d). Taking the cheapest formula in a public
finite menu costs at most log₂ k bits. More generally it suffices
to bound the information I(W;J | T) on the witnessing cubes.
The random subset here is a structural test. No input randomness
is assumed.

## A sharp dimension inequality

In the pointwise setting **K ≤ q + 2d**. Project the coefficient
vectors onto the x coordinates. Their centred vectors 2a−1 lie
in b+V for a linear subspace V of dimension at most q.

Choose a vertex v of the intersection of V-perpendicular with
the cube [−1,1]^K. At least K−q coordinates have magnitude one.
Otherwise a nonzero perpendicular direction supported on the
unsaturated coordinates permits small movements both ways.
Negate v if necessary so that v·b ≥ 0.

Test the union of just those pairs with vᵢ ≥ 0. For every formula,
twice the bill at coordinate i is at least

    |vᵢ| + vᵢ (2aᵢ−1).

For positive vᵢ the right side is 2vᵢaᵢ, and for negative vᵢ
it is 2|vᵢ|(1−aᵢ). Summing gives at least K−q because the dot
product is nonnegative. Apply the d guarantee at this one test.
If each centred vector is within ℓ₁ distance e of b+V the same
argument gives K ≤ q+2d+e.

Equality is possible for every 0 ≤ q ≤ K. On q pairs independently
choose the constant 1 or the number of selected endpoints, taking
the minimum over all choices. On each other pair use half of one
plus the number of selected endpoints. These sums are majorants
of affine dimension q with maximum minimum excess (K−q)/2.

[Lean](../../LinearMatroid/FrontierSlopes.lean) checks charging the
simultaneous flips and the dimension inequality over rationals
given the cube direction, its norm and dot product bounds. The
existence of that direction, entropy argument and comparison
reductions are written proofs.

The general question remains how to produce a transcript with
low local approximation cost in linear comparisons. A small
description of one global optimum alone gives no such estimate
for the random subsets in this test.
