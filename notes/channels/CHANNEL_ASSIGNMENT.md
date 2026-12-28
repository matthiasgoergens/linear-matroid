# Compare covariance rows using a regularised assignment

**Theorem (written proof).** For every matroid on n labels there is
a Las Vegas algorithm using O(n (log₂(2L))³) expected comparisons on
every order, where L=1+log₂ n. This is an existence result in the
comparison model. All structural and prior-dependent searches are free.

We improve [the band argument](CHANNEL_BANDS.md) in two places.
[Integrating the slack](CHANNEL_TIME.md) saves one power of log-log.
The other two come from comparing the covariance rows directly.
The Gaussian interpolation uses their Euclidean distance. Previously
we used just two coordinates of each row to estimate that distance.

## Set-up

Use the local notation of [the band proof](CHANNEL_BANDS.md#local-statement-and-time-scale).
The random prefix A on m labels has entropy T>0, θ=T/m and
B=log₂(2/θ). Write g for the mean squared Euclidean displacement
of winner marginals on learning A. Use the time interval [h,2h]
from [the time argument](CHANNEL_TIME.md#choose-a-time-for-prediction),
with W=V(2h), t uniform in the first half, Δ=c₀h/B, and t'=t+v
for each fixed v∈[0,Δ]. A prime indicates the later posterior.

At time t write p_i for the probability of mask membership, q_i
for min(p_i,1−p_i), d_ij for the probability of disagreement and
C for the covariance matrix of the mask. As before take

    K=⌈(C₀/θ)^10⌉,    k=⌈ln(2K)⌉≥2,    λ=κ/k.

All small and large constants are absolute. We retain the first
[drift estimate](CHANNEL_BANDS.md#two-drift-estimates), the regularity
test, and the [partition](CHANNEL_BANDS.md#the-partition-at-t).
Only the auxiliary probability vectors used to certify that the
partition remains useful will change.

## The assignment

Minimise over doubly stochastic matrices X the objective

    J(X) = ∑_ij [ d_ij X_ij + λ(q_i+q_j) φ(X_ij) ],
    φ(x) = x^(3/2) + (1/k) ∫₀ˣ ln(1+Kz) dz.

On [0,1], φ(0)=0, 0≤φ'≤3 and for x>0

    φ''(x) = 3/(4√x) + 1/(k(x+1/K)).

Choose a symmetric minimiser by transposition and averaging,
breaking remaining ties by least squared norm. Write X for this
choice. Its rows are the new probability vectors. By first-order
optimality X minimises the linear cost given by the gradient at X.
Assignment duality and symmetry give common row and column prices
α_i with

    α_i+α_j ≤ d_ij + λ(q_i+q_j) φ'(X_ij),

with equality at positive entries. Indeed average any optimal dual
with its transpose. The diagonal inequalities give α_i≤3λq_i.
Consequently positive entries require

    d_ij ≤ 3λ(q_i+q_j).                                       (1)

Since |q_i−q_j|≤d_ij, this is at most 7λq_i for small κ.
A regular positive-mass row therefore has at most K positive
entries. We use regular to mean #{j:d_ij<q_i/4}≤K.

## Stability over time

The minimum J(X) is nonnegative and ≤6λ ∑ q_i by the identity
competitor. Its expectation is nonincreasing. Indeed the linear
costs are martingales, q_i are supermartingales and φ≥0, so even
evaluating the old choice in the new objective gives

    E[J'(X) | history at t] ≤ J(X).

Here J' means the objective with later posterior coefficients.
Averaging over t as in the band proof gives

    E[J'(X)−J'(X')] ≤ O(λ W v/h).

By optimality of X' the first-order term at X' is nonnegative.
On each row regular with positive mass at both times, the remainder
from the second term in φ'' alone is at least

    (λ q_i'/(2k)) ∑_j (X_ij−X'_ij)²/(X_ij+X'_ij+1/K)
        ≥ c λ q_i' TV(X_i,X'_i)²/k.

Restrict to the union of supports, of size at most 2K. The sum of
the denominators there is at most four, so the last step follows
by Cauchy–Schwarz. The remaining rows contribute nonnegative
remainders. Thus the expected later mass of rows changing by more
than 1/4 in TV is O(k W v/h) on the regular positive rows.
This is precisely the second drift estimate needed for the partition.
Transfer to earlier mass by the square-root estimate as before.

## Stability between rows at a single time

Consider two regular rows i,j of positive mass with q_i,q_j in the
same band [a,2a). Suppose

    ‖C_i−C_j‖ ≤ β λ a

for small β>0. We show their TV distance is <1/4.
The variance of the bit difference, as in [the covariance estimate](CHANNEL_SPLIT.md#4-partition-once-then-let-the-observation-continue),
implies d_ij≤2√2 βλa, hence |q_i−q_j|≤d_ij.

Fix p_* equal to the first of the two marginals before relabelling.
Swap the indices if necessary so that

    α_i−α_j−(p_i−p_j)(1−2p_*) ≤ 0.

For a column l with x=X_il>y=X_jl the dual conditions give

    λ(q_i+q_l)(φ'(x)−φ'(y))
       ≤ α_i−α_j−(d_il−d_jl)−λ(q_i−q_j)φ'(y)
       ≤ 2|C_il−C_jl| + O(λ d_ij).                            (2)

Indeed d_il−d_jl=(p_i−p_j)(1−2p_l)−2(C_il−C_jl).
By (1), |p_l−p_*|≤d_il+d_ij=O(λa). The price ordering removes
the common term. This is why only the positive row differences
are summed.

On columns where the covariance term dominates the error bound
in (2), use φ''≥3/(4√x) along [y,x]. Their total positive
difference is bounded by

    O(∑_l √X_il |C_il−C_jl|/(λa)) ≤ O(β)

by Cauchy–Schwarz. On all other positive columns use
φ''≥1/(k(x+1/K)). Their total is at most

    O(k d_ij/a) ∑_{l:X_il>0} (X_il+1/K) ≤ O(kβλ).

The two totals sum to TV since both rows sum to one. Choose β
small enough. The first curvature term uses all the coordinates
of the covariance difference, while the second handles the small
uniform error and time stability.

## Finish the comparison argument

Apply the [band partition](CHANNEL_BANDS.md#the-partition-at-t)
with the new rows, increasing the padding radius from 5λa to
30λa and choosing κ sufficiently small. All its expected bad-mass
bounds hold, with c₀ chosen last. If good labels in the same band
have later covariance distance ≤βλa, their later TV distance is
<1/4. Their original TV distance is <1 by the two drift bounds.
A common positive column and (1) put their original disagreement
distance below 28λa, so padding puts them together. For distinct
bands the same relative gap as before already gives covariance
distance at least a constant times the larger band scale.

Thus [the band interpolation](CHANNEL_BANDS.md#one-shared-gaussian-direction-per-band)
works with μ=c₄/k instead of c₄/k². Good crossing pairs have
nonnegative derivative contribution for small c₄. The bad-row
charge uses only that μ is small and is unchanged. Averaging the
initial slack by [integration over time](CHANNEL_TIME.md) gives
expected signed gap at most

    O(√(g/T) W √h) + O(ε μ W √Δ).

The expected total width is Ω(μ W √Δ), where μ√Δ=Ω(√h/B^(3/2)).
Taking ε small and then g≤c T/B³ with c sufficiently small, the
[retained blocks](CHANNEL_BANDS.md#only-sort-the-retained-blocks)
predict u labels with E u≥Ω(W)≥Ω(T/B), mean total errors at most
δ E u/2 and O(Bu) comparisons, given A.

Finally with b=log₂(2L), use [stopped paths](STOPPED_PATHS.md)
as in [the global cost argument](CHANNEL_BANDS.md#global-cost).
The nodes above density 1/L where prediction does not apply cost
O(b³ g) bits each. Their sum costs O(nb³) by total variance.
The other nodes and sorting still cost O(nb). Simulation, minimax
and exact repair give the stated result.

## Further direction

[Tracking the spectral bands](CHANNEL_SPECTRAL.md) improves the
exponent from three to two by using later balls as witnesses for
an earlier random partition.

[Peeling expanding balls](CHANNEL_BALLS.md) removes the spatial
logarithm for a fixed posterior. Carrying that improvement through
time would give a single log-log factor.

## Verification scope

[Lean](../../LinearMatroid/ChannelAssignment.lean) checks the dyadic mass
calculation, support inequality, column subtraction and overlap criterion
over rationals. The stochastic, analytic and optimisation arguments
above remain written proofs.
