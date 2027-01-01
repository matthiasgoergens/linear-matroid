# A half-size minor can hide a long interval of key positions

[Binary orders](../repair/BINARY_ROWS.md) give a separate obstruction even with a freely chosen one-ticket helper and arbitrary decoding.

[Approximate halving](../repair/HALF_COUNTS.md) allows **any**
helper matroid. Is it enough to contract and delete labels of the
given matroid? Consider even a helper that reports its entire
canonical basis, followed by arbitrary decoding.

**No.** On the same grouped rank one representation works by
sampling whole pairs. In another, even under uniform random order,
every minor discarding a fixed fraction of the labels loses a
constant fraction of the count accuracy. The distinction concerns
which presentation one takes minors of. Structural computation can
change presentations for free in our comparison model.

## Two representations

Take the complete bipartite graph with d keys on each side, d even.
Use v = 2d² labels, d per key. The rank F of all labels on keys X
counts edges touched by X. Its increment at i equals the number
of opposite keys arriving later.

* In the first matroid each edge gives a parallel pair, one label
  at each endpoint. Keep a uniform half of the edges with both
  labels. Doubling the resulting counts has expected total absolute
  error O(d^(3/2)) on each order. Each count samples at most d
  wins without replacement, so the variance after doubling is at most d.
* In the second matroid each of the d labels at a key can use
  **any** incident edge, with capacity one per edge. This is the
  [symmetric copy matroid](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies).
  By the matching formula, for available counts w its rank is

      ρ(w) = min_Z F(Z) + w(E−Z),

  with E the set of keys. Indeed in the deficiency formula for
  matching, once a label is included we can include all available
  labels of that key without enlarging the neighbourhood.
  All touched edges can be assigned to the selected endpoints when
  each selected key supplies d labels, so the grouped ranks agree.

Fix any minor of the second presentation with contracted counts c
and surviving counts u. We can take the contracted labels independent
by deleting redundant contractions. Its grouped rank is

    g(X) = ρ(c + u restricted to X) − c(E),

where all of c is included. For precision the argument of ρ at i
is cᵢ + uᵢ [i ∈ X]. Call the greatest minimising Z in this formula
Z(X). It exists by submodularity and increases with X, by trying
intersection at the smaller input and union at the larger one.

## Any decoder, uniform random order

Suppose Σ uᵢ ≤ (1−γ)v for fixed 0 < γ ≤ 1. Given just the minor's
canonical optimum basis, even a randomised decoder has expected
absolute error summed over keys at least

    (γ³/96 − o(1)) v.                                          (1)

At half volume this is (1/768 − o(1))v. The minor can be random
independently of the order. We even allow o(d) expected additional
key comparisons before choosing it and after receiving the basis,
as detailed below. The oracle does not reveal a solver's private
comparison transcript. The result allows keeping any original labels
with their keys, with fixed public tie breaks.

### A constant answer on an interval

Give each key an independent uniform time in [0,1]. Pick a uniform
key i, and hold all other times fixed. At insertion time s write
P_s for the other keys already present and

    xᵢ(s) = g(P_s+i) − g(P_s).

This decreases weakly and lies in [0,uᵢ]. Wherever it is constant,
the **whole basis** is constant. Among bases using that count at i,
the contribution from its common key time is fixed. The order of
all other keys and the public tie costs determine the unique best
one in the class. Equivalently use distinct numerical costs for
the other keys and infinitesimal public offsets for all labels.

For 0 < t ≤ γ/2 let p be the probability xᵢ(t) = uᵢ and q the
probability xᵢ(1−t) = 0. These events witness constant initial
and final intervals. Define A and B as fractions of the opposite
side in Z(P_t+i) and Z(P_{1−t}), respectively.

If xᵢ(t) < uᵢ, the first minimiser contains i. Otherwise it pays
the full extra capacity. Removing i there cannot improve the
objective, so d(1−A) ≤ cᵢ+uᵢ. If xᵢ(1−t) > 0, the second minimiser
excludes i, since including it would make insertion free. Adding i
there gives d(1−B) ≥ cᵢ. Consequently

    𝔼[B−A] ≤ 1−γ + p+q.                                      (2)

### Most early arrivals cannot already occupy most of the graph

For a random prefix X at time t, average the fraction of Z(X) on
the two sides. Its expectation is at most t+(1−t)q. Indeed a key j
outside X already in Z(X) would have zero count at insertion time
1−t with all other times fixed, by nesting. The event of absence
is independent of this test on the other keys.

In A we condition on i already present. Averaging over i from the
left side weights the right-side fraction by |X_left|/(dt).
The mean absolute deviation of this weight from one is at most
1/√(dt) by the binomial variance. Similarly for the other side.
At time 1−t, a present key absent from the greatest minimiser
would get its full count if inserted at t. In fact the minimiser
excluding it then still excludes it when its capacity is removed,
and at every earlier prefix. Conditioning on i absent gives the
same weighting estimate. Therefore

    𝔼 A ≤ t+(1−t)q + 1/√(dt),
    𝔼 B ≥ 1−t−(1−t)p − 1/√(dt).

Together with (2) this gives

    2(p+q) ≥ γ−2t−2/√(dt).                                    (3)

### Convert lengths to errors

Divide counts by d. At time s the true normalised count can be
replaced by 1−s at expected absolute cost at most 1/(2√d), by
binomial variance. We pay this once over the whole experiment.

Let a,b be the lengths of the full-count and zero-count intervals,
each capped at γ/2. They have disjoint interiors even when uᵢ = 0.
A constant prediction on an interval of length a incurs integrated
absolute error at least a²/4 against 1−s, by taking the midpoint.
Condition on the other times and decoder coins. The normalised
expected error is at least

    𝔼(a²+b²)/4 − O(1/√d)
      = (1/2) ∫₀^{γ/2} t (p(t)+q(t)) dt − O(1/√d)
      ≥ (1/4) ∫₀^{γ/2} t (γ−2t) dt − O(1/√d)
      = γ³/96 − O(1/√d).

A uniform key and division by d normalise the total by v, proving (1).

### A few extra comparisons

Fix the preparation coins. Condition on its transcript and the
times of the keys it compared. The other times remain independent
uniforms because the path tests only compared keys. If l keys were
touched, use zero contributions for them in A,B,p,q and in the
interval loss, still dividing by 2d. Equation (2) still holds.
In the weighting argument the number of untouched early keys per
side has mean within lt of dt and variance at most dt. The same
holds for untouched late absences. Allow l/(2d) for exceptional
keys when bounding the side fractions. Thus the two estimates lose
O(l/d) in addition to their old errors, including the omitted
weights. The replacement by 1−s costs at most another l/d.
These losses average to o(1).

After the oracle answer, with all other times and coins fixed,
a decision to compare i anywhere on a constant interval must
occur throughout that interval. Until its first such comparison
all responses are identical. Discard those intervals, losing at
most their lengths in the integrated lower bound. Averaged over
the uniform key this costs at most twice the expected number of
postprocessing comparisons divided by 2d. This proves the extension.

## A larger bound for doubled counts plus offsets

For Σuᵢ ≤ d² and predictions 2Δg + z with any fixed real vector z,
a different common prior forces expected total error at least

    (d²−d)/24 = (1−1/d)v/48.                                  (4)

Here the minor and offsets are chosen before the order. Use a
pure order with probability 5/6, one whole side first, choosing
the side fairly. With probability 1/6 use a balanced order, first
a uniform independent half of each side together. Internal orders
can be arbitrary. Write P and M for the respective conditional
mean errors, N = d², g(E) = N/2 + δ, and

    h = Σ (d/2 − uᵢ)₊,   w = g(left)+g(right)−g(E),   q = N/2−w.

On the two pure orders the true count at every key differs by d.
The minor counts differ by at most uᵢ, and the offsets cancel.
Thus P ≥ h. Summing the signed differences from first side to
last gives P ≥ N−2w = 2q. Since w ≤ g(E) and w ≤ Σuᵢ−g(E),
we have |δ| ≤ q.

For the balanced prefix S define its deficiency at ideal capacities

    D(S) = max_Z [ c'(Z) + (d/2)|Z ∩ S| − F(Z) ],

where c' clips c at d/2 and then removes any excess above total
N/2. The second removal costs at most (−δ)₊ since c(E)+g(E) ≤ N.
From the minimum formula,

    g(S) ≥ N/2 − D(S) − h − (−δ)₊.

Indeed the cost on Z is F(Z)−c(Z)+u(S−Z). Clipping c costs at
most the shortages on Z by cᵢ+uᵢ ≤ d. Replacing the ideal
capacities outside Z costs at most the remaining shortages.

**Deficiency estimate.** 𝔼 D ≤ (d²+d)/16. The expected maximum is
convex and nondecreasing in c', so first fill to total N/2 and
then bound by the largest value at a vertex of that capped simplex.
Every vertex places d/2 on exactly d keys. Two fractional entries
would admit a transfer either way. Let t be the number of those
keys also in S. The combined counts are d on t keys, zero on t
keys, d/2 elsewhere. Omit zero keys from Z without loss. With k
remaining keys at most k²/4 edges are counted twice. The excess
is at most

    k²/4 − (d/2)(k−t)₊ ≤ t²/4,

since k ≤ 2d−t. Now 𝔼 t = d/2 and Var t ≤ d/4 by independence
across sides and nonpositive covariance within each. This proves
the estimate.

Finally take signed prediction error on S minus that on its
complement. The offset cancels in expectation and F(S) = 3N/4.
Consequently

    M ≥ 4𝔼 g(S) − 2g(E) − N/2
      ≥ (N−d)/4 − 4h − 2|δ|.

Thus M+5P ≥ (N−d)/4, proving (4).

[Lean](../../LinearMatroid/MinorHalf.lean) checks the scalar
shortfall, deficiency, mixture and interval inequalities. The
matroid and distributional arguments are written proofs.
