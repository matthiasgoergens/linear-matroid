# Track spectral bands of the posterior covariance

[Selecting a single ramp](../general/CHANNEL_RAMPS.md) reduces the exponent to one.

**Theorem (written proof).** On every matroid and every input order
an exact randomised algorithm uses O(n (log₂(2L))²) expected
comparisons, L=1+log₂ n. Structural and distributional searches
may take arbitrarily long.

This saves one logarithm over [regularised assignments](CHANNEL_ASSIGNMENT.md).
We track the square root of the covariance and hash its high spectral
components. The actual partition is chosen at the earlier time.
[Growing balls](CHANNEL_BALLS.md) at the later time supply witnesses
independent of the hash randomness.

## Parameters

Use the [prefix observation process](CHANNEL_SPLIT.md#1-a-time-interval-with-enough-uncertainty)
and the [integrated slack estimate](CHANNEL_TIME.md). On m labels
the cheap prefix mask A has entropy T>0 bits, θ=T/m, B=log₂(2/θ)≥1,
and g is the sum of variances of the winner probabilities given A.
Take the interval [h,2h] supplied by that estimate, t uniform on its
first half, and t'=t+v, 0≤v≤Δ≤h/2. Write C for the posterior covariance
at t, S=√C for its positive semidefinite square root, and q_i for
the smaller posterior bit probability. Primes refer to t'. We have

    W=V(2h)≥Ω(T/B),    V(h)≤4W,    h≥Ω(θ),    V(x)=E tr C(x),
    E slack(t) ≤ O(√(g/T) W √h).

Fix an arbitrarily small constant ε>0. We activate labels of
expected total q mass Ω(W), partitioned into blocks of size exp(O(B))
at time t. In each of two cases we obtain

    μ √Δ = Ω(√h/B).

For each v, outside labels of expected total q+q' mass O(εW),
every pair with distinct perturbations in the
[band interpolation](CHANNEL_BANDS.md#one-shared-gaussian-direction-per-band)
will satisfy ‖C'_i−C'_j‖ ≥ ‖U_i−U_j‖. Constants on εW
are absolute. Auxiliary constants may depend on ε.

## 1. Square-root drift

For arbitrarily small fixed η>0,

    E ‖S'−S‖_F² ≤ O_η(B W v/h) + η W/B.                       (1)

Clip eigenvalues of C to [l,H], with l=c θ/B² and H=C₀ B/θ.
Use small c and large C₀ depending on η. Let f(0)=0 and
f'(x)=ln(clip(x)/H). Then f is convex and nonincreasing with
|f(x)|≤x ln(H/l). Its scalar Bregman remainder at x evaluated at y
dominates (√clip(y)−√clip(x))². Indeed clipping both arguments can
only decrease the remainder by monotonicity of f'. The clipped
remainder is b ln(b/a)−b+a for a=clip(x), b=clip(y), and subtracting
the square gives 2a(z² ln z−z²+z)≥0 for z=√(b/a).

Expand the trace remainder for C,C' in their two orthonormal
eigenbases. It is the sum of scalar remainders weighted by squared
inner products of eigenvectors. The same expansion for the squared
Frobenius distance of the clipped square roots proves the matrix
inequality. Since E_t C'≼C by total covariance and f'(C)≼0, the
linear term has nonnegative conditional expectation. Hence expected
tr f(C) is nondecreasing. Averaging its increment over t costs
O_η(B W v/h) by cancellation of the overlapping intervals.
At either time the expected squared price of removing clipping is
at most

    ml + (2/(hH)) ∫_h^{2h} E tr(C(x)²) dx ≤ ml + 8W/(hH),

using −V'=E tr(C²). The squared triangle bound with factor three
gives (1).

## 2. Split the spectrum

For integer j let r_j(s)=min(2^j,(s−2^j)_+). For s≥0 the ramps
sum to s. All differences for x,y≥0 have the same sign, so

    ∑_j (r_j(x)−r_j(y))² ≤ (x−y)².

The mixed eigenbasis expansion gives
∑_j ‖r_j(S')−r_j(S)‖_F² ≤ ‖S'−S‖_F². In particular we can
concatenate different subsets of ramps in different rows without
spending the drift budget twice.

Use the randomly shifted bands q_i∈[a,2a) from
[the band argument](CHANNEL_BANDS.md#the-partition-at-t). In each
band let D be a power of two in [B²√a,2B²√a). Define Y_i to be
row i of the concatenated matrices r_j(S) for 2^j≥D. Use the same
cutoff at t'. Then

    ‖Y_i‖ ≤ ‖S_i‖ ≤ √(2a),
    ‖Y'_i−Y'_j‖ ≤ ‖C'_i−C'_j‖/D                             (2)

for i,j in the same original band. Indeed the Gram matrix for that
cutoff is F=∑ r_j(S)², with F≼C²/D² and F≼C. For s≥2D the
last full ramp has value ≥s/4, so F dominates 1/16 times the
part of C with square-root eigenvalues at least 2D.

Exclude q_i<τ=c₁θ/B and rows with (C²)_ii>K a², where
K=(C₂/θ)^12. These exclusions have expected q mass ≤εW by
mτ and E tr(C²)≤8W/h at the random time, taking c₁ small and
C₂ large. For the remaining rows choose one random threshold
uniform on [1/32,1/16] for ‖Y_i‖/√a. Call rows above it high
and the rest low. Choose the class of greater **expected** q mass
for activation, before the experiment. Its expected mass is Ω(W).

Here are two local population bounds, with r=1/256.

* Among high rows in one band, every ball of radius r√a in Y
  centred at such a row has O(K) labels. For each neighbour
  F_ij≥c₂ a by the norm lower bound and Cauchy–Schwarz applied
  to Y_i and Y_j−Y_i. Also (F²)_ii≤(C²)_ii by simultaneous
  diagonalisation.
* Among low rows a ball of radius r√a in S has O(B⁴) labels.
  Let P project onto square-root eigenvalues below 2D. Then
  ‖S_i P‖²≥a/2−16‖Y_i‖²≥a/4 since C_ii≥q_i/2.
  Each neighbour has inner product ≥a/8 with this projected row
  after projection. The squared sum of these inner products
  over all labels is at most 4D² C_ii=O(B⁴ a²).

## 3. Common exceptions

Choose fixed boundary tolerances so the expected q mass within them
of the shifted band boundaries (in log scale) or of the random
high threshold is ≤εW each. Mark these and the excluded rows bad.
Also mark rows with excessive relative drift of √q or excessive
drift of Y in units √a. Use a sufficiently small fixed tolerance
so good rows stay strictly inside their bands and on their original
side of the threshold with fixed margins at t'. This costs O(εW)
by (1), the ramp inequality and [the marginal drift estimate](CHANNEL_BANDS.md#two-drift-estimates)
when Δ≤c₀ h/B with c₀ sufficiently small. All such q bounds
transfer to q' using that same marginal estimate. Choose η and
then c₀ arbitrarily small after all the tolerances are fixed.

Good rows in different bands have covariance distance at t' at
least a constant times the larger band scale by the relative gap
in q' and the variance of the bit difference. For good rows in the
same band but different classes this follows from (2) and the margin.
It remains to handle pairs in different active blocks of one band.
The following partitions use only the initial data, including rows
that may later be marked bad.

## 4. Low case

Use Δ=c₀h/B^(3/2), μ=c₃/B^(1/4). Mark additionally rows with
‖S'_i−S_i‖>c₄√a/B^(1/4), at expected cost O(εW) by (1).
Partition the low rows in each band by random centres in S distance,
with uniform radius between r√a/4 and r√a/2 and a random permutation.
The local population bound gives blocks of size O(B⁴).
Except for probability ε per row the block contains its entire
low neighbourhood of radius c₅√a/B^(1/8). Indeed the usual
[random radius proof](CHANNEL_SPLIT.md#4-partition-once-then-let-the-observation-continue)
costs O(c₅ log(2B)/B^(1/8)), uniformly small for small c₅.
Mark failures bad.

If ‖C'_i−C'_j‖≤2μa, then

    ‖S'_i−S'_j‖² = (e_i−e_j)ᵀ C' (e_i−e_j) ≤ 2√2 μa.

Thus good such pairs are in the same block by choosing c₄ and c₃
sufficiently small compared with c₅.

## 5. High case

Use Δ=c₀h/B², μ=c₃. Normalise Y_i by √a, writing y_i for the
result. We use a random hash of vectors of norm ≤2. Embed them
on the unit sphere by appending a positive coordinate to y/4.
This changes distances by constant factors. Take the first index
in an independent sequence of standard Gaussian vectors whose
inner product with the embedded point exceeds R=C₃√B. Only finitely
many ramps above the cutoff can be nonzero.

For two points at original distance d the probability of different
indices is O(Rd). For one trial rotate one unit vector to the other
along the shorter arc. A threshold crossing has probability at most
the arc length times O(exp(−R²/2)), by polar coordinates in the
plane (conditional on radius ≥R there are two boundary angles).
Divide by the probability of at least one hit, ≥c exp(−R²/2)/R
by integrating the Gaussian density over [R,R+1/R]. Conversely
for d≥r/4 the probability of the same index is at most
O(R exp(−c_r R²)). A simultaneous hit requires the sum of
the projections to exceed 2R, and its variance is bounded
strictly below four. Divide by the same hit probability.

Use only activated high rows within each band for the following
hash and annulus tests. Within each hash value take components of pairs
at distance ≤r/4. Mark a row bad if it shares its value with any
row in its band at distance in [r/4,r]. This costs at most ε per
row by the O(K) population bound and large C₃. Any component
containing an unmarked row lies in its radius-r ball, by following
paths from that row. Split oversized components into singletons,
using the population bound as cap. All their rows were already
marked. This finishes the actual partition.

### Later witnesses

Fix v. Before looking at the hash randomness discard the common
exceptions and rows with ‖y'_i−y_i‖>c₆/√B, using the original
normalisation at both times. This costs O(εW) in expectation by
(1) for sufficiently small η,c₀. Join the remaining high rows
of each band when ‖C'_i−C'_j‖≤2μa. By (2) each edge has later
y length ≤2μ/B².

In this auxiliary graph repeatedly take a ball whose outer boundary
has size at most ε times its size, remove the ball, and mark and
remove the boundary. We can take radii at most M=⌈C₄ B⌉.
Indeed up to that radius every vertex reached is within
2c₆/√B+2Mμ/B² of the centre in the original y metric. Choose C₄
so (1+ε)^M exceeds the O(K) population cap, then c₆ and μ small
so the distance is ≤r/8. Growth must slow before radius M, even
in the remaining induced graph. The boundary costs O(εW) in
expected mass since the bands have factor two.

For each ball compare the original hash of every member with that
of the centre. The ball construction is independent of the hash,
so the expected fraction of mismatches is at most

    O(C₃√B (2c₆/√B+2Mμ/B²)) ≤ ε

by making c₆ and μ sufficiently small. Mark these mismatches.
Every surviving auxiliary edge now lies within one ball and has
equal hash values and original distance ≤r/4. It was therefore
joined in the actual partition, except in oversized components
already paid for. This argument bounds exceptions for each v
separately. It needs no simultaneous hash guarantee over future
observations.

## 6. Comparison bound

Give each active row the perturbation U_i=μa(e_block+e_band)
with orthogonal directions, and other rows zero. By the separation
just proved, taking c₃ small, only pairs incident to bad labels
can lose in the [Gaussian interpolation](CHANNEL_BANDS.md#one-shared-gaussian-direction-per-band).
In applying its charge, a good inactive row has perturbation
scale zero. When its partner is bad and active, charge the bad
one by its block bound. For larger active scales charged to a
smaller or inactive bad label the good partner has q'≥a as
required. Thus the expected signed gap is at most

    O(√(g/T) W √h) + O(ε μ W √Δ).

The expected total width is Ω(μ W √Δ) and μ√Δ=c₃√c₀ √h/B
in both cases. Hence g≤c T/B² suffices for the
[retained block argument](CHANNEL_BANDS.md#only-sort-the-retained-blocks),
taking ε small, then the construction constants, then c small.
Given A this predicts u labels with E u≥Ω(W)≥Ω(T/B), mean
errors ≤E u/128, and O(Bu) comparisons.

Use [stopped paths](STOPPED_PATHS.md) as in the
[global cost argument](CHANNEL_BANDS.md#global-cost). With b=log₂(2L),
nodes above density 1/L where prediction fails the hypothesis
cost O(b² g) bits. Their sum is O(nb²) by total variance.
The other nodes and sorting cost O(nb). Simulation, minimax and
exact repair give the claimed result.

## Verification scope

[Lean](../../LinearMatroid/SpectralDrift.lean) verifies the scalar ramp
energy, drift and capture inequalities on finite lists. The matrix,
probability and comparison arguments are written proofs.
[Finite checks](../../scripts/check_channel_spectral.py) test the trace remainder,
expected drift and spectral feature bounds on 500 random priors with
three possible observations each, including singular covariances.
