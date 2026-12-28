# Use all posterior uncertainty scales together

**Written bound.** For any matroid on n labels, on each input,
the expected number of comparisons to return the exact minimum
basis is O(n (log₂(2L))⁶), where L=1+log₂ n.

This sharpens [the noisy prefix argument](CHANNEL_SPLIT.md).
Weight the analysis by posterior uncertainty instead of choosing
one scale. Also partition the original disagreement metric. The
auxiliary probability vectors only have to certify an overlap
of supports, so we can afford constant drift in total variation.

## Local statement and time scale

Use the notation and process from [section 1](CHANNEL_SPLIT.md#1-a-time-interval-with-enough-uncertainty).
The prefix A has entropy T>0, θ=T/m, B=log₂(2/θ), G is the true
basis, and g is the sum of expected squared movements of winner
probabilities upon learning A. Given A, whenever g ≤ c T/B⁶,
we can predict u labels with E u ≥ Ω(T/B), expected total errors
≤ δ E u/2, and O(Bu) comparisons. Here δ=1/64 and c is a sufficiently
small absolute constant.

Let V(t) be expected total posterior mask variance. Among dyadic
times x=t*/2^j, j≥0, up to the entropy half-life t*, maximise xV(x).
The maximum is Ω(T/B) by the earlier time estimate. Put h=x/2
and W=V(2h). Thus

    W ≤ V(t) ≤ 2W on [h,2h],     hW ≥ Ω(T/B),     W ≥ Ω(T/B).

Write p_i(t)=Pr_t[i∈A], q_i(t)=min(p_i(t),1−p_i(t)), and
d_ij(t)=Pr_t[exactly one of i,j in A]. The expected sum of q is
between W and 4W on this interval. Fix a small ε>0. Take t uniform
on [h,3h/2] independently of the process, and Δ=c₀ h/B for a
sufficiently small c₀. Compare t and t'=t+v for each fixed
v in [0,Δ], using primes for later values.

## Two drift estimates

For arbitrarily small fixed η>0, taking c₀ sufficiently small,

    E ∑ (√q_i'−√q_i)² ≤ η W.                                 (1)

Indeed this is bounded up to a constant by the drop in the sum of
expected bit entropies as in [section 2](CHANNEL_SPLIT.md#2-freeze-a-set-of-labels).
The sum at h is O(B W) by Jensen. Integrating the drop over t
leaves just the two end intervals of length v, giving O(v B W/h).
Thus deleting indices with relative square-root drift above any
fixed tolerance costs arbitrarily little expected mass at both
times, since q'≤2q+2(√q'−√q)² and conversely.

For the second estimate use K=⌈(C₀/θ)^10⌉ and k=⌈ln(2K)⌉≥2.
Let λ=κ/k with a small constant κ>0, and define

    z_ij=(q_i−d_ij/λ)_+,    F_i=‖largest K entries of z_i‖_k,
    D_i=F_i−e q_i.

Use all entries if K>m. We have q_i≤F_i≤e q_i. The key is that
D_i is convex in the posterior law. It is the supremum over
nonnegative K-sparse vectors y of dual norm ≤1 of

    (∑ y_j−e) q_i − ∑ y_j d_ij/λ.

Here ∑ y_j≤K^(1/k)≤e, and q_i is concave. Thus E ∑ D_i is
nondecreasing and lies in [−4eW,0].

Call a row regular when #{j:d_ij<q_i/4}≤K. On regular rows of
positive mass set w_ij=(z_ij/F_i)^k. If regular at both times,
the convexity remainder of D_i dominates

    F_i' (1−∑ w_ij^(1−1/k) (w_ij')^(1/k))
        ≥ c₁ q_i' TV(w_i,w_i')²/k.

Indeed take the old maximising y_j=w_ij^(1−1/k) and support its
nonpositive multiple of q_i by a tangent (either branch at a tie).
The difference between the new supremum and that same y at the
new state already gives the bound by [the affinity inequality](CHANNEL_SPLIT.md#3-compare-neighbourhoods-over-time).
On all other rows also choose a supporting plane. Its linear part
has zero expected change by the posterior martingale property.
Integrating as in (1) bounds the expected sum of remainders by
O(v W/h). Therefore rows with TV drift >1/4 among regular
positive rows at both times cost O(k v W/h) in expected later
mass. By (1) both mass costs can be made ≤εW.

## The partition at t

Call a row tiny if q_i<τ=c₂ θ/B for sufficiently small c₂.
The total tiny mass is ≤εW. At either time the expected number
of irregular nontiny rows is ≤εW. Indeed each neighbour counted
in the regularity test contributes at least q_i/4 in covariance
by C_ii≥q_i/2 and |C_ii−C_ij|≤d_ij. The time density is ≤2/h.
Use ∫ E‖C‖_F²≤m to bound the count by O(m/(h K τ²)), then
h≥Ω(θ/B), W≥Ω(T/B) and large C₀. Take C₀ after c₂.

Use bands [a,2a) with a=2^(j+U) for integer j and a single
independent uniform U in [0,1]. At t activate all regular nontiny
rows. In each band partition active labels by the metric d at t,
using a random radius in [a/32,a/16] and a random permutation
of the centres as in [section 4](CHANNEL_SPLIT.md#4-partition-once-then-let-the-observation-continue).
A ball of radius a/8 has size ≤K by regularity. Blocks have size
≤K, and except with probability ≤ε per label the block contains
the entire same-band active neighbourhood of radius 5λa by the
same padding argument. Choose κ sufficiently small.

For each v mark the following labels bad.

* Tiny or irregular at either time, or failing padding at t.
* Within a small fixed distance of a band boundary in log₂ q at t,
  or exceeding a sufficiently small fixed relative square-root
  drift tolerance. Choose the distance first so that the expected
  boundary mass is ≤εW, then the tolerance so that good labels
  remain in their original bands a fixed relative distance from
  the boundaries.
* Regular positive rows at both times with TV drift >1/4.

Thus E ∑_bad(q_i+q_i')=O(εW) uniformly in v by the two drift
estimates, taking c₀ last. Zero masses use the tiny rule. The
implicit constant here is absolute.

For good labels in different blocks at time t we have

    d_ij' ≥ c₃ max(a_i,a_j)/k²,                               (2)

where a_i denotes the initial band scale. Different bands follow
from the relative gap in q' and |q_i'−q_j'|≤d_ij'. In the same
band of scale a, suppose d_ij'<c₃ a/k². The later z rows differ
entrywise by at most (1+1/λ)d_ij' and together have support ≤2K.
Their k-norms are ≥a. Normalising and taking powers as in section 3
of the earlier proof gives TV(w_i',w_j')≤O(k d_ij'/(λa))<1/4.
The old rows therefore have TV<1, so have a common positive
coordinate. By the triangle inequality d_ij<λ(q_i+q_j)≤4λa,
contradicting padding.

## One shared Gaussian direction per band

Set μ=c₄/k² with a sufficiently small constant c₄. Use the
[posterior interpolation](CHANNEL_SPLIT.md#5-compare-a-block-perturbation-to-the-posterior-martingale)
with row U_i=μ a(e_D+e_a) on active block D of band a. All block
and band directions are mutually orthogonal. Inactive rows have
U_i=0. In this section write a_i=0 for inactive labels.

For distinct i,j, the later covariance rows satisfy

    √2 ‖C_i'−C_j'‖ ≥ min(d_ij'/2,q_j'/2)

by the variance of the bit difference. Thus (2) excludes a negative
derivative contribution on good pairs, using j of larger scale.
As before let L_ij be the nonnegative mixed Hessian weights. For
each v<Δ the row mass from an active i across its own block is at
most 1/(μ a_i √(Δ−v)). The mass from any label outside a band a
to that band is at most 1/(μ a √(Δ−v)), by differentiating along
the common band direction.

Charge each losing pair to a bad endpoint, choosing the larger
scale when both are bad. For a charged endpoint i:

* Pairs to equal or smaller scales cost ≤4μ a_i/√(Δ−v) altogether
  by its block bound, since the unweighted deficit is ≤4μ² a_i²
  and only crossing pairs lose. When a_i=0 this part is empty.
* Each larger scale a costs ≤4μ a/√(Δ−v) by the band bound. Its
  endpoint j is good, so q_j'≥a. A loss requires d_ij'<a/2 by
  covariance separation for small c₄, hence q_i'>a/2. The sum of
  all these dyadic scales is ≤4q_i'.

This gives an absolute O(εμW/√(Δ−v)) bound on expected derivative
loss. Integrate and condition on block signs, averaging away all
band directions. Exactly as in the earlier interpolation the
expected signed gap relative to the true basis is at most

    √(2Wg) + O(ε μ W √Δ).

The first term uses V(t)≤2W. Block signs remain independent,
with width w_i=√(2Δ/π) μ a_i. Expected total width is Ω(μ W √Δ)
since active mass at t has expectation at least (1−2ε)W.
Furthermore

    μ² W Δ ≥ Ω(T/B⁶).

Choose ε small enough, then c in the local hypothesis small enough,
to make six times the gap at most δ/4 times expected total width.

## Only sort the retained blocks

Apply [score windows](HEAT_WINDOWS.md#4-recover-decisions-from-a-mean-gap)
conditional on the observation history and partition. The sum of
width times error probability is at most six times the expected
gap, averaging also over grid offsets. Before any real comparisons
discard blocks whose conditional expected fraction of mistakes
exceeds δ/2, conditioning also on offsets. Each block has a single
width, so at least half the total width survives in expectation.
The other blocks need no comparisons since the fragment minors
are determined structurally. Sorting retained blocks costs O(Bu)
for u retained labels, and their expected errors are ≤δ E u/2.
Since each width is O(μ √Δ), E u≥Ω(W)≥Ω(T/B). This proves the
local statement.

## Global cost

Use [the same client](CHANNEL_SPLIT.md#6-arbitrary-matroids) with
L=1+log₂ n, b=log₂(2L), ignoring prediction below θ=1/L. The
low-density nodes cost O(n) bits and the nodes using prediction
cost O(nb) bits by disjointness and E u≥Ω(T/B). The others have
T≤O(b⁶ g), costing O(nb⁶) bits by the total variance budget.
Local and final sorting cost O(nb). The expected error budget is
unchanged, so simulation, minimax and repair give the claimed
O(nb⁶) expected comparisons on each input.

## Verification scope

[Lean](../../LinearMatroid/ChannelBands.lean) checks the supporting-plane
sign, transfer between masses, dyadic sum, larger-band charge condition
and width pruning over rationals. [Finite tests](../../scripts/check_channel_bands.py)
exercise the new convexity remainder under conditioning on a binary
observation. Neither verifies the full stochastic or comparison
argument. Those remain written proofs.
