# Looking at a prefix through Gaussian noise

[Using all uncertainty scales](CHANNEL_BANDS.md) reduces the log-log exponent to six.

This replaces the [epoch lemma](RANDOM_EPOCH.md) in the
[stopped-path algorithm](STOPPED_PATHS.md). We use one experiment
both to locate groups and to compare their scores.

**Local theorem.** Under any prior let A be a cheap prefix on m labels,
G the greedy basis, T=H(A)>0 in bits, θ=T/m, B=log₂(2/θ), and

    g = E ‖E[1_G | A] − E 1_G‖².

Given A, if g≤c T/B^13, we can predict u memberships with

    E u ≥ Ω(T/B²),     expected errors ≤ δ E u/2,

using O(Bu) further comparisons. Here δ=1/64 and c>0 is sufficiently
small. The expectation includes the prior. Decisions about blocks
use a noisy observation of A generated after learning A.
Extra information about the order is ignored.

## 1. A time interval with enough uncertainty

Identify A with its indicator. Observe Y_t=tA+W_t with W standard
Brownian motion independent of the input. Given Y_t the posterior
weights on masks x are proportional to their prior weights times
exp(x·Y_t−t‖x‖²/2), by multiplying the Gaussian increment densities.
Thus the endpoint suffices. Let p(t) and C(t) be posterior mask mean
and covariance, and V(t)=E tr C(t).

For any function f of the mask, its posterior mean has differential

    d E_t f = Cov_t(f,A) · (dY_t−p(t)dt).

Indeed differentiate the ratio of the finite exponential sums by
Itô's rule. The innovation in parentheses has conditional drift
zero by the tower law and quadratic variation matrix I dt. Thus
dp=C times the innovation. Applying the same rule to squared means
and to the entropy of the posterior mass vector gives

    −V'(t)=E ‖C(t)‖_F²,       −(E H_t(A))'=V(t)/(2 ln 2).

For entropy the quadratic term for posterior mass π_x is
−π_x‖x−p‖²/(2 ln 2). All sums are finite and the martingale
coefficients for entropy are bounded since x log x is bounded on
[0,1].

Stop at deterministic time t* when expected entropy first halves.
This exists since Y_t/t recovers A in the limit. Up to t* we have
V(t)≥Ω(T/B). Indeed the mean sum of minority probabilities is at
most 2V, and marginal entropy and Jensen bound expected entropy
by m times binary entropy at the mean minority rate. Invert
H₂(x)≤x log₂(e/x). Thus t*=O(B), and ∫₀^{t*}V=Θ(T).

There is a dyadic interval [h,2h] inside this range with

    h V(2h) ≥ Ω(T/B),       h V(h) ≤ O(T).

Discard an initial interval of length c₀ T/m for small c₀.
Of the O(B) dyadic intervals descending from t* intersecting the
remainder, one has integral Ω(T/B). Take its preceding half-sized
interval and use monotonicity. The upper bound follows by integrating
from zero. Write V*=V(2h), so V(h)≤O(B V*).

## 2. Freeze a set of labels

Fix a sufficiently small constant ε>0 throughout. Constants below
can depend on ε. Split [h,2h] into Θ_ε(B³) equal intervals. On
one interval [s,s+H], H=Θ_ε(h/B³), the drop in the sum of expected
individual bit entropies is at most ε' V*/B for an arbitrarily
small fixed ε'. This follows by telescoping since that sum at h
is O(B V(h)) by the same marginal estimate. The drop from s to
any later time in the interval equals the expected sum of binary
relative entropies from the later marginals to the earlier ones.

Let q_i(t)=min(p_i(t),1−p_i(t)). Choose a deterministic dyadic
a≤1/8 maximising a P, with P=E #{i:q_i(s)≥2a}. We have

    aP ≥ Ω(V(s)/B),    E #{i:q_i(s)≥a/2} ≤ 4P.

Indeed discard q below V(s)/(4m), then sum the remaining O(B)
dyadic bands. In particular a≥Ω(θ/B²), P≥Ω(T/B²).

Choose a fixed threshold b in [a,2a] such that the expected number
within γa of b is ≤ εP, by averaging with γ sufficiently small.
Call labels with q_i(s)≥b selected. Their expected count lies
between P and 2P. At any later time in the interval mark as unstable
the labels near the threshold at s, and those with

    |√q_i(t)−√q_i(s)| ≥ γ√a/10.

The expected number is ≤2εP for ε' small enough. Squared changes
of these square roots are bounded by a constant times the binary
relative entropy (use the squared Hellinger bound from −ln x≥1−x
applied to the square-root likelihood ratio, and take minima).
Consequently stable selected labels have q_i(t)≥b+γa/2 and stable
unselected ones have q_i(t)≤b−γa/2.

## 3. Compare neighbourhoods over time

Write d_ij(t)=Pr_t[A_i≠A_j], a random pseudometric with martingale
entries. Set r=a/16, K=⌈(C₀/θ)^10⌉ for large constant C₀,
and k=⌈ln(2K)⌉≥2. A row is overloaded when more than K labels
have d_ij<2r, counting itself. Whenever q_i≥a/2, each such entry
has C_ij≥a/4−2r since |Cov_t(A_i,A_i−A_j)|≤d_ij.
At times with density at most 2/H on the interval the expected
number of overloaded rows with q_i≥a/2 is therefore at most

    O(m/(H K a²)) ≤ εP,

using ∫ E‖C‖_F²≤m, H≥Ω_ε(θ/B⁴), and the bounds on a,P.
The time sampling here is independent of the channel.

Define z_ij=(1−d_ij/r)_+. Let F_i be the k-norm of the K largest
entries of this row (or all if shorter). This convex function of
the disagreement row lies between 1 and e. On a nonoverloaded
row let w_ij=(z_ij/F_i)^k, a probability distribution.
Two nonoverloaded rows at the same time satisfy

    TV(w_i,w_j) ≤ O(k d_ij/r).

Indeed the k-norm of the difference of z rows is at most
(2K)^(1/k) d_ij/r by the triangle inequality. Normalising costs
at most a factor two. Passing to k-th powers costs at most 2k
by Hölder and the mean value theorem.

For times t<t' consider the convexity remainder of F_i between
the two disagreement rows, using a supporting plane at t given
by a maximising K-sparse nonnegative dual vector for the k-norm.
Where both rows are nonoverloaded this remainder is at least

    F_i(t') [1−∑_j w_ij(t)^(1−1/k) w_ij(t')^(1/k)]
        ≥ c₁ TV(w_i(t),w_i(t'))²/k.

The plane uses the raw affine entries 1−d/r, hence lies below
the positive-part evaluation. For the last inequality interpolate
the affinity exponent between zero and 1/2 by concavity of one
minus affinity, then use Cauchy–Schwarz on the square roots.
The remainder is always nonnegative and its conditional expectation
is the expected increase of F_i by the martingale property.

Choose t uniformly on the first half of [s,s+H]. Put Δ=c₂ H/B³
for sufficiently small c₂. For each fixed 0≤v≤Δ, summing expected
remainders over labels selected at s from t to t+v gives O(P v/H).
Indeed the expected sum of their F_i is nondecreasing and bounded
by 2eP, so the integrated difference telescopes at the two ends.
Thus, except for εP labels in expectation, selected rows regular
(nonoverloaded) at both times change in TV by at most κ/k.
Here κ is a small fixed constant chosen before c₂.

## 4. Partition once, then let the observation continue

At t activate just the selected rows stable and regular at t.
Their expected count E u is between (1−3ε)P and 2P. Partition
them by TV distance of w at t. A TV ball of radius 1/2 contains
at most K active labels, since intersecting supports imply
d_ij(t)<2r. Choose a radius uniformly in [1/8,1/4] and a random
permutation of active centres. Assign each active label to the
first centre within this radius, allowing assigned centres to
continue claiming points. Blocks have size ≤K.

With probability ≥1−ε each active point has its entire active
TV neighbourhood of radius 4κ/k in its block. Indeed at radius R
put N(x) equal to the number of centres within x of that point.
For l=4κ/k the first centre within R+l suffices if it lies within
R−l. The failure probability is at most ln N(R+l)−ln N(R−l).
Averaging R bounds it by 16l ln K by cancellation, small enough
for κ sufficiently small.

For each fixed v in [0,Δ] declare bad all labels unstable at either
time t,t+v, selected labels overloaded at either time, active
points failing padding and active rows failing the TV change bound.
The expected number is O(εP), uniformly in v. All good selected
labels are active. For two good labels in different blocks, or
one active and one inactive, we have at time t+v

    d_ij ≥ c₃ a/k².

Indeed the latter case follows from the gap in minority rates.
In the former case any smaller distance would give TV distance
≤κ/k at the later time by section 3, hence ≤3κ/k originally.
This contradicts padding. Choose c₃ small depending on γ,κ.

The covariance rows give actual score separation. If i is good
and active, then at this later time

    √2 ‖C_i−C_j‖ ≥ Var(A_i−A_j | Y) = d_ij−(p_i−p_j)²
                                   ≥ min(d_ij/2,a/2).

For i≠j use the projection on e_i−e_j. For d≤1/2 use |p_i−p_j|≤d,
otherwise use also |p_i−p_j|≤1−a.

## 5. Compare a block perturbation to the posterior martingale

Give each active label in block D the row U_i=M(e_D+e₀) with
M=c₄ a/k² for a sufficiently small fixed c₄. Inactive rows are
zero. The extra shared direction e₀ is orthogonal to the block
directions. Hold U fixed from t onward. Let J(x)=max_basis x(B)
and J_ξ its smoothing by independent normals of scale ξ>0. For a
fresh standard normal vector Z put

    Ψ(v)=E J_ξ(p(t+v)+√(Δ−v) UZ).

By Itô's rule and Gaussian differentiation, as in
[growing blocks](GROWING_BALLS.md#bound-the-loss-by-counting-both-sides),

    2Ψ'(v)=E ∑_{i<j} L_ij (‖C_i−C_j‖²−‖U_i−U_j‖²).

Here the covariance is at t+v and L_ij is minus the mixed Hessian
entry averaged over Z. The Hessian is a graph Laplacian by
[matroid submodularity](HEAT_WINDOWS.md#2-a-short-gaussian-interpolation).
The time derivative contributes −UUᵀ and the martingale contributes
CCᵀ. Fixed smoothing justifies differentiation, and all coefficients
are bounded for fixed m,ξ.

Good pairs contribute nonnegatively by section 4. Each bad active
label has incident L mass across its block at most 1/(M√(Δ−v)),
by differentiating its smoothed inclusion probability using Z_D.
For a bad inactive label use Z₀ instead, bounding its incident
mass to **all** active blocks at once. Indeed inclusion probabilities
are in [0,1], E|Z₀|≤1 and zero row sums convert the block derivative
to the crossing sum. Other pairs have identical perturbations.
Thus the loss in the derivative is O(εPM/√(Δ−v)), since each
squared perturbation distance is at most 2M².

Integrate, let ξ decrease to zero, and use Jensen at the endpoint
to bound E J(p(t+Δ)) by E rank(A). Write p_G(t) for the posterior
winner marginal vector. The remaining mean slack is

    E rank(A)−E[p(t)·p_G(t)] ≤ √(V(s) g).

Indeed rank(A)=|A ∩ G|, so this is a sum of conditional covariances.
Replace G by E[1_G | A] since the observation uses only A. Its
expected residual variance is at most g and V(t)≤V(s). The posterior
uses the observation history through t, ignoring the actual A and
the underlying noise tape. Conditional on t, the endpoint Y_t is
sufficient even given Y_s.

At v=0 condition on the independent signs of Z_D, averaging out Z₀.
Jensen bounds the expected gap relative to the true basis for
scores p_i(t) plus a common fair signed width w=√(2Δ/π) M per
active block by

    √(V(s) g) + O(ε P w).

Use [score windows](HEAT_WINDOWS.md#4-recover-decisions-from-a-mean-gap)
conditionally on the history and partition. Their integrated bound
gives at most six times this mean gap divided by w in expected
active membership errors. Only active blocks need sorting. Now

    P w ≥ Ω(P a √h / B⁵) ≥ Ω(V(s) √h / B⁶),
    h V(s) ≥ Ω(T/B).

Hence g≤c T/B^13 suffices. First take ε small for the absolute
error term, then c sufficiently small for the other term. Since
ln K=O(B), this proves the local theorem.

## 6. Arbitrary matroids

Use the [stopped-path client](STOPPED_PATHS.md#construct-the-client)
with L=1+log₂ n and b=log₂(2L). If θ≥1/L and the new local
hypothesis holds, predict and fix, otherwise split without fixing.
The client obtains A through the path simulator. It can generate
the two observations by independent Gaussian increments given A.
The tape is independent of the input. The simulator may condition
on that tape, but the client's predictor uses only the indicated
observations. For entropy accounting reveal fresh tape when used,
or bound path entropy given the entire tape by the entropy of the
full client answer transcript given that tape. In the latter chain
rule, dropping unused coins from each conditioning set only increases
the bound. The local guarantee averages over the fresh coins. Only branch and comparison answers need
encoding. All choices induce finite comparison trees after caching
queries. No numerical computation on actual weights is involved.

The [variance and size budgets](STOPPED_PATHS.md#two-budgets-over-the-client-transcript)
give ∑ E g=O(n), ∑ E m=O(nL). The low-density splits cost O(n)
bits. At prediction nodes B≤b, so expected split entropy totals
O(nb²) by disjointness of fixed labels. At all remaining nodes
T≤O(b^13 g), giving O(n b^13) bits. Sorting costs O(nb) including
the final intervals. The expected error budget is δn by one-fixing.
The path lemma, [minimax and exact repair](BATCH_VARIANCE.md#5-convert-to-an-exact-worst-input-algorithm)
therefore give the written bound

    O(n (log₂(2L))^13)

expected comparisons on every input. This improves the square-root
bound asymptotically only. No efficient RAM implementation follows.


## Verification scope

[Lean](../../LinearMatroid/ChannelSplit.lean) checks scalar inequalities
for covariance separation, overload, movement near the threshold
and the squared signal bound in rational arithmetic.
[Finite checks](../../scripts/check_channel_split.py) exercise the capped kernel
on random bit tables and their two conditional laws, including
the supporting plane, TV remainder and spatial estimate. These
checks do not simulate the continuous channel. The stochastic
calculus, partition, comparison argument and composition remain
written proofs.
