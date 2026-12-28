# One spectral ramp per active label

**Theorem (written proof).** For every matroid on n labels there is
a Las Vegas algorithm using O(n log₂(2L)) expected weight comparisons
on each input, where L=1+log₂ n. Structural and prior-dependent
searches are free. This gives no efficient total running time.

We improve [the spectral argument](../channels/CHANNEL_SPECTRAL.md) by selecting
the ratio between spectral scale and row energy. A large ratio allows
a large block, but amplifies separation enough to pay for it. This
dispenses with the Gaussian hash and the split into high and low cases.

## 1. Time and drift

Use [the prefix channel](../channels/CHANNEL_SPLIT.md#1-a-time-interval-with-enough-uncertainty)
on m labels. The cheap prefix mask A has entropy T>0 bits, θ=T/m,
B=log₂(2/θ)≥1, and g is the sum of variances of conditional winner
probabilities given A. The [integrated slack estimate](../channels/CHANNEL_TIME.md)
gives a dyadic interval [h,2h] with W=V(2h), where V is the expected
trace of the posterior mask covariance, and

    V(h)≤4W,   h≥Ω(θ),   W≥Ω(T/B),   hW≥Ω(T/B),
    E slack(t) ≤ O(√(g/T) W √h).

Here t is uniform on [h,3h/2]. For the extra hW inequality discard
intervals with hW<cT/B before averaging slack. Only O(B) intervals
remain after the lower cutoff on h, so this costs arbitrarily little
of the Ω(T) total for small c.

Write C for the posterior covariance at t, S=√C and primes for
the same quantities at t'=t+v, with v fixed in [0,Δ], Δ≤h/2.
Use the ramps R_j=r_j(S), r_j(s)=min(2^j,(s−2^j)_+), j integral.
From [square-root drift and the ramp inequality](../channels/CHANNEL_SPECTRAL.md#1-square-root-drift),

    E ∑_j ‖R'_j−R_j‖_F² ≤ O_η(B W v/h) + η θ⁵ W.                (1)

For this smaller additive error take clipping limits c θ⁶/B and
C₀/θ⁶ with c small and C₀ large depending on η. The removed tails
cost O(mc θ⁶/B + W θ⁶/(h C₀)) and the log ratio is O_η(B).
Also E tr(C²)≤8W/h by integration of −V'.

Let e_ij be the squared norm of row i of R_j. We will use

    e_ij ≤ 4^j,    tr C/16 ≤ ∑_ij e_ij ≤ tr C,
    ∑_ij 4^j e_ij ≤ tr(C²),
    ‖(R'_j)_i − (R'_j)_l‖ ≤ 2^(−j) ‖C'_i−C'_l‖.              (2)

Indeed the ramps sum to s and one full ramp is at least s/4 for
s>0. Each nonzero term requires 2^j≤s. For the last inequality
apply r_j(s)≤s²/2^j in the eigenbasis to the difference of unit
vectors. Infinite sums of nonnegative terms use monotone convergence.

## 2. Select a ratio

For z=1,2,4,... put a_j=4^j/(4 z^16), depending on z. There is
a fixed z, chosen from the prior before observation, with

    E ∑_{i,j : e_ij≥4a_j} a_j ≥ c₁ W/z.

For each positive e_ij take the first z satisfying the test. Its
price is at least e_ij/(4·2^16) by minimality and (2). Sum over
z and use ∑ 1/z=2. For this z keep only scales satisfying

    a_j ≤ A₀ = C₁/(h z^8).

The discarded price in the preceding expectation is at most
E tr(C²)/(4 z^16 A₀) ≤ 2W/(C₁ z^8) by (2). Take C₁ large.
At least c₁ W/(2z) remains. Since the sum of allowed prices per
label is at most 4A₀/3, this implies

    z^7 ≤ O(m/(hW)) ≤ O(B/θ),     log₂(2z)=O(B).

In particular θ⁵ z⁵ is bounded by an absolute constant. Very small
scales can optionally be dropped once their geometric sum times m
is below c₁ W/(4z).

Choose a common independent threshold b uniform in [1,2]. A label
qualifies at j if ‖(R_j)_i‖≥b√a_j. Activate it at the **largest**
allowed j where it qualifies, if any. Since prices grow by four,
the expected total activated price is Ω(W/z). At all scales
together the expected price of qualifying pairs is at most 4W,
by (2). The same O(W) bound holds with threshold 1/2.

## 3. Partition and exceptions

Set

    d=d₀/z²,   Δ=c₀ h/(B z⁶),   μ=c₂ z⁴.

Fix an arbitrarily small ε>0. We will spend O(εW/z) in expected
exceptional price. A charge is to a **label and scale** (i,j)
and costs a_j even for a label inactive at that scale.

* Mark pairs with normalised norm ‖(R_j)_i‖/√a_j within d of b.
  Their expected price is O(d W) by the threshold-1/2 bound.
* At each j partition just the labels activated there, in the
  Euclidean metric on their ramp rows divided by √a_j. Each ball
  of radius 1/2 centred at an active point has ≤16 z^16 labels.
  Indeed for the centre row x and any such neighbour y in original
  units, x·y≥‖x‖²/2. Summing squared inner products over all rows
  costs at most 4^j ‖x‖² by the operator norm bound. Use a random
  permutation of centres and uniform radius in [1/8,1/4]. Assign
  to the first covering centre. Mark a pair at its active scale
  if its entire active d-ball is not in its block. For d≤1/16
  this probability is O(d log(2z)). In distance order the l-th
  centre can split the ball only within d of its distance and
  when first among the l centres. Sum the harmonic series to the
  local population cap. Thus expected price is O(d log(2z) W).
* For each fixed v mark pairs with ‖(R'_j−R_j)_i‖>d√a_j/4.
  Their expected price by (1) is at most
  16 d^(−2) (O_η(c₀ W/z⁶)+η θ⁵ W).

Take d₀ small, then η and c₀ small in that order. The promised
exception budget follows uniformly in v. All markings are for
analysis only.

## 4. Compare at the larger price

As in [the band interpolation](../channels/CHANNEL_BANDS.md#one-shared-gaussian-direction-per-band),
give an active label i at scale j in block D the row

    U_i = μ a_j (e_D + e_j)

in orthogonal block and scale directions. Other rows are zero.
If a pair i,l loses in the derivative, let j be the larger active
scale, with i activated there. Then

    ‖C'_i−C'_l‖ < ‖U_i−U_l‖ ≤ 2μa_j.

Suppose neither (i,j) nor (l,j) is marked. In units √a_j the
two later ramp rows at j are at distance at most μ/z⁸ by (2).
The original distance is therefore at most μ/z⁸+d/2 ≤ d for
c₂≤d₀/2. Since i qualifies with margin, l also qualifies at j.
By maximality of the scale it is activated there as well. Padding
puts both labels in one block, contradicting the loss.

Charge each losing pair to one marked endpoint at j. For an
endpoint active there the sum of mixed Hessian weights to other
blocks is at most 1/(μa_j√(Δ−v)) by differentiation in its block
direction. For an endpoint outside j the same bound to the whole
of j follows by differentiation in the scale direction. These
are exactly the [two derivative bounds](../channels/CHANNEL_BANDS.md#one-shared-gaussian-direction-per-band).
The squared deficit is at most 4μ²a_j². Hence the expected loss
after integration is O(ε μ√Δ W/z).

Conditioning on the independent block signs as before, the expected
signed score gap is therefore at most

    O(√(g/T) W √h) + O(ε μ√Δ W/z).

The expected sum of widths is Ω(μ√Δ W/z), and the cancellation
that pays for all the scales is

    μ√Δ / z = c₂√c₀ √(h/B).

Choose ε small, then the construction constants, then c small.
For g≤c T/B the gap is small enough for
[score windows and pruning](../channels/CHANNEL_BANDS.md#only-sort-the-retained-blocks).
The retained blocks carry at least half the expected width with
at most 1/128 expected errors per retained label on average.
Each width is at most √(2/π) μ√Δ A₀. The retained count u thus has

    E u ≥ Ω(W/(z A₀)) = Ω(hW z⁷) ≥ Ω(T/B).

Only retained blocks need sorting, costing O(u log₂(2z)) comparisons.
All choices use the prior and the noisy observation generated from
the known prefix. In particular no later covariance is queried.

## 5. Global time in the comparison model

From [stopped paths](../channels/STOPPED_PATHS.md) reuse only the client, its
two budgets and the path lemma. We give the transfer for this
different local hypothesis directly. Put b=log₂(2L), δ=1/64.
After learning a split use section 4 when θ ≥ 1/L and g ≤ cT/B,
and otherwise continue without predictions. Its mean errors are
at most δ E u/2 conditionally on the preceding client transcript,
averaging over the split. Hence the same one-fixing argument gives
δn mean final bit errors. The budgets are Σ E m = O(nL) and
Σ E g ≤ n/4 + δn/2.
Below θ=1/L split entropies sum to O(n) in expectation. Above
that threshold B≤b. If g>c T/B the split costs O(bg) bits, giving
O(nb) by the variance budget. Otherwise T≤O(b E u), so these
splits and local sorting cost O(nb) in expectation by disjointness.
Leaf sorting also costs O(nb). The path lemma therefore gives a predictor
of mean comparison cost at most K n b for each prior, for a common K.

For this fixed matroid the finite comparison game has loss

    comparisons / (K log₂(2L)) + wrong bits / δ.

Prune repeated comparisons, so only finitely many deterministic
trees with mask outputs are needed. Each prior has mean loss at
most 2n against its predictor. Finite minimax gives a mixture with
mean loss at most 2n separately on each order. Its expected errors
are therefore at most n/32. Use a fresh mixture on every minor in
[exact square repair](../channels/BATCH_VARIANCE.md#5-convert-to-an-exact-worst-input-algorithm).
The expected sum of child sizes is at most n/2 + 8n/32 = 3n/4.
Summing over generations with the nondecreasing factor log₂(2L)
proves the claim.

[A stronger retention estimate](../channels/CHANNEL_RETENTION.md) pays all
prediction splits in linear total entropy and replaces sorting by
small exact solves. It isolates the remaining full logarithmic loss
on the splits for which prediction does not apply.

## Verification scope

[Lean](../../LinearMatroid/RampBands.lean) checks the threshold margin and
geometric price bound, complementing the [ramp inequalities](../../LinearMatroid/SpectralDrift.lean).
[Finite checks](../../scripts/check_channel_ramps.py) test spectral inequalities,
price capture and the larger-scale charge on 300 posterior changes,
including observations forcing previously distinct bits to agree.
They use finite ramp ranges and omit the block construction. The
stochastic and comparison arguments remain written proofs.
