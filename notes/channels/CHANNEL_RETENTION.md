# Pay the whole split entropy with the retained labels

**Local theorem.** In the [single-ramp theorem](../general/CHANNEL_RAMPS.md),
under the same condition g≤c T/B, we can strengthen the expected
number of predicted labels from Ω(T/B) to **Ω(T)**. The error
guarantee and the block size bound are unchanged.

This matters even when the density θ=T/m tends to zero. The predicted
labels now pay the entire information cost of the split at which we
make the prediction. We also reduce the cost of the local solves
and terminal intervals by applying the general theorem on small minors.

[A narrower spectral test](CHANNEL_RANGE.md) bounds the remaining
entropy using the spread of the conditional spectral energy.

## 1. How long does a bit stay uncertain?

Use the [Gaussian prefix channel](CHANNEL_SPLIT.md#1-a-time-interval-with-enough-uncertainty).
Let p be the posterior probability of one mask bit, v=p(1−p)=C_ii
its conditional variance, and 0<r≤1. For any h>0,

    ∫_h^{2h} E[v(x) 1_{v(x)≥r}] dx ≤ 12 ln(1+1/r) E v(h).       (1)

To prove this, take the concave symmetric function F vanishing
at both endpoints with

    −F''(p)=1/(p+r)+1/(1−p+r).

Thus F'(0)=ln(1+1/r) and F(p)≤2v ln(1+1/r) by the two endpoint
tangents. On v≥r the curvature is at least 1/(3v), since
(p+r)(1−p+r)=v+r+r²≤3v. The quadratic variation rate of p
is ‖C_i‖²≥v² because its own coordinate is v. Itô's formula
therefore gives (1) by integrating the drop in expected F.
The derivatives are bounded for each positive r. Correlations
with the other bits only increase the quadratic variation rate.

## 2. A second cap on the prices

In [the time choice](CHANNEL_TIME.md#choose-a-time-for-prediction)
keep the extra hW≥Ω(T/B) requirement from the ramp proof, and
also require

    hW ≥ c₀ T min(√h,1/h).

The dyadic sum of the minimum is bounded by an absolute constant,
geometrically at both ends. Thus for small c₀ we still have Ω(T)
total lower sum before choosing the interval by its slack.

Put R=min(1,C₀/h³) with a sufficiently large absolute C₀.
At t uniform in [h,3h/2], the expected sum of v_i(t) over
v_i(t)≥R is at most W/64. For R=1 this is automatic. Otherwise
sum (1) and use V(h)≤4W to bound the sum by

    96 W ln(1+h³/C₀)/h.

This is uniformly small since ln(1+x³)/x is bounded on x≥1.

Now restrict the initial averaging over ratios z to entries
e_ij with v_i(t)<R. Their expected energy is still at least
W/16−W/64 by ∑_j e_ij≤v_i. This restriction is **only for
the averaging argument**. For an entry counted at z,

    4a_j ≤ e_ij ≤ v_i < R.

Thus after choosing z we can impose the extra deterministic
scale cutoff a_j≤R without affecting the captured lower bound.
Apply the previous trimming at A₀=C₁/(h z⁸) too. Use all labels
at the remaining scales, so membership in the averaging set
plays no role in comparing two labels. All threshold, block,
exception and interpolation estimates hold unchanged.

As in the [width argument](../general/CHANNEL_RAMPS.md#4-compare-at-the-larger-price)
the mean number u retained satisfies

    E u ≥ Ω(W/(z min(R,A₀)))
        ≥ Ω(W max(1,h³)/z),       E u ≥ Ω(hW z⁷).

Take the geometric mean of these last bounds. For h≤1 it gives
Ω(W√h z³), and for h≥1 it gives Ω(W h² z³). The extra time
requirement proves E u≥Ω(T z³) in both cases.

## 3. Only one kind of split can still cost a log-log factor

Write L=1+log₂ n, b=log₂(2L). Run the
[stopped-path client](STOPPED_PATHS.md#construct-the-client).
Define the following sum over its random internal nodes, taking
each conditional prior immediately before the corresponding split.

    D = E ∑ { T : θ≥1/L and g>c T/B }.

For every prior the client can predict with at most n/64 mean
wrong bits and expected comparison cost

    O(n log₂(2b) + D).                                         (2)

Indeed below density 1/L the split entropy costs O(n) overall.
On prediction nodes the stronger local theorem pays O(n) in
total split entropy by disjointness. D accounts for the other
split entropies. It is at most O(nb) by total variance.

To replace local sorting, use **one common grid offset per block**
as in [score windows](SCORE_WINDOWS.md#convert-the-integral-to-a-comparison-algorithm).
Widths are constant within each block. Each label still has the same
uniform marginal offset, preserving the integrated error estimate.
Prune whole blocks by expected error fraction conditional on the
chosen grids, before learning local comparisons. A retained block
requires only a direct sum of ordinary fragment minors. A label
occurs at just one height in its own block. Constructing the minors
uses only unweighted information, including the simultaneous
fragment choices at those heights.

The block size is ≤16 z^16=exp(O(b)) since log(2z)=O(B) and B≤b.
Apply the **already proved** [general comparison bound](../general/CHANNEL_RAMPS.md)
to these small problems with fresh randomness. It costs O(log₂(2b))
expected comparisons per label, uniformly over orders. Use the
same solver in the terminal intervals, whose sizes are O(L²)
except on an event of probability O(n^−2). Sorting on that event
costs negligible expectation. The total size of all the solves is
at most n. Conditioning the client on their comparisons costs at
most their expected count in bits, and the simulator and variance
budgets work as before. This proves (2) without an inductive
assumption on a better universal bound.

Consequently, any sequence of priors requiring Ω(nb) expected
comparisons even for this error tolerance must spend Ω(nb) on D.
In fact for some fixed α>0 and K>0, nodes with

    θ≤L^(−α),    θ≥1/L,    c T/B < g ≤ K T/b

must supply Ω(nb) entropy. The part with B<2α b costs O(α nb)
by total variance. The part with g>K T/b costs O(nb/K).
Choose α small and K large. For the rest B≥2α b implies
θ≤L^(−α) for sufficiently large n. This is a necessary condition
for hardness at that scale, without any assertion that such priors exist.

[Lean](../../LinearMatroid/ChannelRetention.lean) checks the curvature
and geometric-mean inequalities. The stochastic estimate and the
comparison reduction are written proofs. The worst-input bound
for arbitrary matroids remains O(n log log n).
