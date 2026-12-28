# A fresh half of the survivors is almost a basis when sampling stalls

[Shared padding](../structure/SHARED_PADDING.md) transfers prediction accuracy with
arbitrarily small loss even when almost every half is a basis.

The [single-insertion bonus](MASK_BOUNDARY.md) has a structural
consequence for the **remaining** problem. If the bonus and the sample
rank shortfall are small, the survivors can be turned into two disjoint
bases on which a new random half has very small expected rank deficit.
We can transfer loser certificates from this instance to the original.
Only one sample needs solving.

This gives a second route to moving the [paid density](../prediction/PAID_DENSITY.md)
threshold strictly below 3/4. It asks for certificates only on balanced
matroids satisfying a random-rank condition. The [weak prediction
route](TILT_PAIR.md) asks for a smaller advantage on all balanced
matroids. Neither sufficient condition is established in general.

## The transfer on a fixed input

Minimise in an arbitrary strict order on n labels, rank k. Let S and T
be independent fair product masks. Buy the greedy basis F(S) of the
restriction to S. Let K(S) contain all labels which raise rank over
their cheaper predecessors in S, irrespective of their own sampling
coin. Then F(S) = S ∩ K(S), and all global winners belong to K(S).
Write

    d = k − E r(S),       D = E |K(S) △ K(T)|,
    z = E |K(S)| = 2(k−d).

Let V count in expectation the distinct sampled winners expelled by
trying every single outside insertion separately. We can identify
K(S) and all these additional losers in expected O(n) comparisons
once F(S) is known. The [boundary inequality](MASK_BOUNDARY.md)
gives D² ≤ 8zV.

**Fresh-half lemma.** For the random survivor restriction the expected
rank deficit on a fresh half is

    J = E [k − r(T ∩ K(S))] ≤ d + D/4.

Indeed restricting T to the survivors can cost at most the number of
F(T) labels discarded. At each label i, the event that i survives T
but fails S ignores the T coin at i. Exactly half its probability
contributes to the expected number discarded. The two directions of
disagreement have equal probability by symmetry, giving D/4 in total.
This argument does not condition on the observed K(S) when invoking
symmetry. T is a proof device.

## Two actual bases

For the realised K = K(S) compute the mean deficit j of a fair half of
K by free enumeration. Its rank is k since it contains every global
winner. Choose a partition of K into two parts whose ranks sum to at
least 2k−2j. A fair split achieves this in expectation. Keep a basis
of each part. Extend each independently to rank k using fresh parallel
copies of labels of K. Put all copies last in public order. The
resulting matroid N has 2k positions partitioned into two bases.

Let b count the dummy copies, l the discarded real labels of K, and
write Δ(N) = k − E rank_N(fair half). Then

    b ≤ 2j,      l = |K|−2k+b,      Δ(N) ≤ j+l/2.

The last bound couples the fair masks on the common labels. Each
omitted label would have been sampled with probability 1/2, and
additional copies cannot reduce rank. In particular

    E b ≤ 2d+D/2,     E l ≤ D/2,     E Δ(N) ≤ d+D/2.

Every real loser in N is a global loser. All dummy labels come last,
so this is simply persistence of rejection from a restriction.
Discard dummy reports. The algorithm never needs to test a real
weight against a fabricated value. We use K before removing the
single-insertion victims, so any certificates obtained by these two
methods must be combined by union, not added blindly.

The near-uniform rank condition also controls the entire random
prefix profile. Couple all Bernoulli rates using one uniform variable
per label. For rates ≤ 1/2 use monotonicity of nullity, and for rates
≥ 1/2 use monotonicity of rank. The maximum over all rates of
min(sample size,k) minus sample rank is bounded by the sum of the
nullity and rank deficit at the half mask. Thus its expectation is
at most 2Δ(N), including at the random cutoff selecting exactly k
labels. This concerns a fresh random order, not the real price order.

## A quantitative sufficient condition

Suppose for fixed 0 < η,β ≤ 1 we can always certify at least βk
losers in expectation on any two-base matroid of rank k satisfying

    Δ(N) ≤ ηk,

in expected O(n) comparisons. The solver need only work on that
promise, which we can test structurally. Equivalently we may ask for
winners by duality, since Δ is unchanged by dualising and complementing
the fair mask.

Set e = min(η,β)/128. For every fixed input with k ≥ n/8 the one
paid fair sample plus expected linear additional comparisons now
certifies in expectation at least

    n − 2k + e² n

losers. Run the filter and the single-insertion tests, and use the
promised solver whenever eligible. No estimate of V or D is required.

* If 2d+V ≥ e²n, the filter and victims already suffice.
* Otherwise D² ≤ 8nV gives D ≤ 4en and J ≤ 2en. Hence both
  expected padding and expected Δ are at most 4en. By Markov the
  promise fails with probability at most 32e/η ≤ 1/4. The real
  reports from N contribute at least 3βk/4−4en ≥ βn/16 in
  expectation, all inside K. Count these in addition to the ordinary
  filter rejections, ignoring the victims for this lower bound.

For k < n/8 the ordinary bound n−2k alone suffices for the following
application. Use the construction in the reversed dual of a matroid
of rank fraction at least 3/4−e²/8. The reported losers are original
winners. Pay a = d₀/(d₀−1) per purchased label for a fixed integer
d₀ large enough that a−1 ≤ e²/2. Expected payment is an/2.
In the larger-k case the net gain is at least e²n/2, and in the
smaller-k case it is at least n/4−e²n/4. Thus the paid game is easy
already at floor 3/4−e²/8. This conclusion is conditional and still
leaves the lower density range.

Conversely a sequence attaining the paid endpoint as d₀ grows would
give two-base instances with Δ/k tending to zero on which no uniform
linear-comparison procedure can guarantee a positive constant fraction
of loser certificates. The hard object here is the survivor restriction.
The sampled restriction used in [mask replay](MASK_REPLAY.md) has
different guarantees. Random rank behaviour alone can be misleading,
as [free padding](../rivals/UNIFORM_WINDOW.md) illustrates for exact optimisation.

## Verification

[FilterResidual.lean](../../LinearMatroid/FilterResidual.lean) proves the
rank transfer, the symmetrised coin arithmetic, the padding estimates
and the small-deficit estimate. The averaging, construction of the
parallel extensions, and paid-game implication are written arguments.
Run `python3 -B scripts/check_filter_residual.py` for exact enumeration on all
32,768 ordered binary matrices with three rows and five columns,
including all pairs of masks and every fresh mask on the constructed
padded instances.
