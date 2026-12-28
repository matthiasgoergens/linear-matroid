# The drift cost depends on spectral spread

The [retention argument](CHANNEL_RETENTION.md) leaves a bill D
for split entropies on nodes that give no prediction. Here is a
more selective test for those nodes. Even a very low spectral
scale works if enough energy is concentrated near it.

Use the [ramp notation](../general/CHANNEL_RAMPS.md) and the time interval
chosen with the extra retention condition. At t uniform on [h,3h/2],
write v_i=C_ii and R=min(1,C₀/h³) with C₀ from the retention proof.
Define the deterministic masses

    P_j = E ∑_{i : v_i<R} e_ij,        e_ij = ‖(R_j)_i‖².

Their total is at least 3W/64 and at most 4W. Let Q be the
minimum length of an interval J of consecutive integer indices
carrying at least W/64. Then 1≤Q≤O(B). Indeed at the low end
∑_{4^j≤l} P_j≤4ml/3, while ∑_{4^j≥H} P_j≤8W/(hH) by (2)
of the ramp proof. Take l=c W/m and H=C/h with c small and C
large, using hW≥Ω(T/B).

**Local result.** There is a dyadic ratio z≥1, computable from
the prior, such that prediction with E u≥Ω(T z³) and the usual
error bound works whenever

    g ≤ c T z⁵ / Q.                                           (1)

Blocks have size O(z^16), log₂(2z)=O(B). A larger z makes the
condition easier to meet.

[Tracking individual bits](CHANNEL_MARGINAL.md) gives an independent
criterion and a limitation of both tests on the same family.

## Proof

Take a minimising interval J and restrict the initial price
averaging to its entries with v_i<R. For each dyadic z≥1 the
prices are a_j=4^j/(4z^16). Take the largest z for which

    E ∑_{j∈J, i : v_i<R, e_ij≥4a_j} a_j ≥ c₁ W/z.

Such a ratio exists by the [same geometric summation](../general/CHANNEL_RAMPS.md#2-select-a-ratio),
with a smaller absolute c₁. The left side is O(z^(−16)) for
fixed J,m. Trimming at A₀=C₁/(hz⁸) loses at most half the
promised amount, exactly as before. Impose the further cap a_j≤R,
which holds automatically on the counted entries. In the actual
algorithm consider all labels at the remaining scales of J.

For J=[p,q] apply the [clipped trace argument](CHANNEL_SPECTRAL.md#1-square-root-drift)
with limits 4^p and 4^(q+1). Every ramp in J is unchanged on
clipping the covariance eigenvalues and taking square roots.
Consequently there is **no cost for removing the tails**. The
ramp contraction and the logarithm of the ratio give, uniformly
for 0≤s≤Δ≤h/2,

    E ∑_{j∈J} ‖R_j(t+s)−R_j(t)‖_F² ≤ O(Q W s/h).

Here the convex trace potential has derivative between −Q ln 4
and zero. Its initial expected absolute value is at most
4W Q ln 4, regardless of the absolute location of J.

Set d=d₀/z², Δ=c₀ h/(Q z⁵), μ=c₂ z⁶. The price of drift
exceptions in expectation is O(c₀ W/(d₀² z)). Threshold and
padding exceptions still cost O(d₀ W/z). The larger-price test
requires μ/z⁸≤d/2, which holds for c₂≤d₀/2. Thus the
[interpolation and pruning](../general/CHANNEL_RAMPS.md#4-compare-at-the-larger-price)
go through with

    μ√Δ / z = c₂√c₀ z^(5/2) √(h/Q).

The slack condition is precisely (1) for small enough c. The
two price caps imply E u≥Ω(T z³) by the retention proof.

## Consequence for the remaining entropy

Use (1) as the prediction trigger above density 1/L. The cost
in [the distributional bound](CHANNEL_RETENTION.md#3-only-one-kind-of-split-can-still-cost-a-log-log-factor)
becomes

    O(n log₂(2b) + E ∑_{nonpredicting nodes above cutoff} g Q/z⁵),

where L=1+log₂ n and b=log₂(2L). In particular a uniform bound
Q/z⁵=O(log₂(2b)) along this client suffices for O(n log log log n)
expected comparisons and n/64 mean errors under that prior.

If even approximate prediction at this tolerance requires Ω(nb)
along a sequence of priors, Ω(nb) entropy must come from
nonpredicting nodes with **both** Q≥α b and z≤K, for some fixed
α>0 and K. Indeed the entropy outside these two conditions
is O((α+K^(−5))nb) on such nodes by total variance and Q=O(b).
Take α small and K large. Hence on these costly nodes no interval
of fewer than α b consecutive spectral indices carries W/64 of
the specified energy. A single narrow cluster moving to arbitrarily
small eigenvalues across nodes cannot by itself cause this loss.

There is a second restriction inside the chosen J. The total
expected energy of entries with v_i<R and e_ij<4^j/z^16 is
O(c₁ W/z). For each such positive entry the first qualifying
ratio is strictly larger than z. Charge its energy to at most
4·2^16 times its first qualifying price. By maximality of z,
the expected price at each larger ratio y is below c₁ W/y.
Sum the dyadic tail. We may take c₁ small enough that at least
W/128 energy remains in entries with e_ij≥4^j/z^16. Thus on
the costly nodes many ramp rows retain a constant fraction of
their operator-norm bound in this energy-weighted sense.

These restrictions concern the conditional mask laws along the
client. The general O(n log log n) bound still applies.

[Finite checks](../../scripts/check_channel_range.py) exercise the interval clipping
identity, the trace remainder, expected drift and the final ratio
tail inequality on random mask distributions. The analytic argument
above remains a written proof.
