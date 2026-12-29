# A random reference basis with exactly the right marginals

[Certain calibrated partners](CALIBRATED_BRIDGE.md) can hide arbitrary matroid optimisation on one designated label per pair. Every marginal is half, yet all comparisons outside the designated labels together reveal nothing about their answer.

[The cutoff sweep](WINDOW_SWEEP.md) charges every known comparison
simultaneously, with arbitrary offsets. It gives a lower bound on
information learned about the real basis using the cost of coupling
its full law to independent uniforms.

[Uniform random prefixes](UNIFORM_WINDOW.md) can hide an arbitrary
optimisation instance. Even with exactly calibrated zero shifts,
the synthetic partner laws on all shallow minors can be exponentially
close to those for ordinary selection.

[Partner pairs](PARTNER_PAIRS.md) give a partial answer to the
persistence question below when partner probabilities approach one.

Fix a prior on the unknown strict order of an n-element matroid M.
Let G be the minimum basis and p its vector of inclusion probabilities.
All the statements below work for **any** mixture of bases with these
marginals. The synthetic priorities are independent of the true order.

We can generate a basis with the same one-label probabilities as G by
giving each label i a deterministic offset yᵢ and running greedy on

    Uᵢ − yᵢ,     Uᵢ independent uniform on [0,1].

Recompute the offsets whenever comparisons change the posterior.
We can also split into ordinary ordered slices whenever the answer
is preserved, then calibrate each slice separately.

**Theorem.** Use the same synthetic uniforms before and after a step.
Let Tᵢ be the threshold in [0,1] such that i wins iff Uᵢ < Tᵢ, ignoring
null ties. Let qᵢⱼ be the probability that j supplies the threshold
when it is interior. Primes refer to recalibrated values. Define C as
the expected sum of the **unshifted** uniforms of synthetic winners.
Then, averaging over the real transcript as well,

    E Σᵢ (Tᵢ − T'ᵢ)² ≤ 4 E(C' − C),
    E Σᵢⱼ |qᵢⱼ − q'ᵢⱼ|³ ≤ 1024 E(C' − C).                    (1)

The bills telescope over any finite adaptive tree, even with a fresh
calibration at every step. C starts nonnegative and ends at most n/2.
We can compare pairs, reveal entire answers on disjoint pieces, and
choose the next split based on everything learned. Keep solved pieces
as frozen membership bits. All costs here are potentials. Computing
the synthetic distribution does not ask any real weight comparisons.

Unlike [fixed shifts](PIVOTAL_GRAPH.md), the ranges can be arbitrarily
far apart and both thresholds can depend on the same j even after
conditioning. The second bound pays also for changes between labels
that **stay together**. It controls cubic variation, not the number
of distinct pairs ever becoming frequent through many tiny changes.

## Calibrate even on a proper face

Let u(B) and y(B) denote sums on a basis. Maximise over real y

    L(y) = E min_B [U(B) − y(B)] + y·p.

Translation by a common constant changes nothing. For any gap larger
than one between consecutive sorted offsets, let A be the high side.
Every optimal basis takes r(A) there, since the two priority ranges
are disjoint. Decrease all offsets in A until the gap is one.
Each optimum still fills A almost surely, so L increases by the
decrease times r(A) − p(A), which is nonnegative. Repeating and
translating gives a maximiser in the compact box [0,n]ⁿ by continuity.

The minimum is unique almost surely. Its coordinate difference
quotients are bounded by one, so the gradient of L is p minus the
synthetic inclusion vector. At a global maximum it vanishes. This
proves exact calibration, including zeros, ones and tight subsets.
Moreover C = max L is the least E U(B) among all couplings of U to
bases with marginals p. Indeed all couplings pay at least L(y) and
the calibrated one attains equality. Equality requires that very
same optimal basis almost surely. Thus nonunique offsets do not
affect the response function up to null sets. C is continuous in p
by the compact box for fixed M, and is convex as a maximum of affine
functions.

## What a split costs

At a node, take any further observations of the input. On each
outcome we may replace M by a direct sum of slices, contracting
earlier blocks and restricting to the current one, provided G is
still a basis of that sum. It is then still optimal. More generally
any subfamily of bases given by a matroid and retaining G works.
When several pieces are present take their direct sum. Calibrate
to the new conditional marginals, using independent synthetic U.
The resulting basis H is feasible in M. Averaged over the outcomes
its marginal vector is p by conditional expectation. Consequently
for the old synthetic optimum B,

    E[(U−y)(H) − (U−y)(B)] = E C' − C.

For each draw match B − H to H − B by feasible exchanges at B as
in [probe stability](PROBE_STABILITY.md). Each pair's priority gap
bounds each of its endpoints' distances from its old threshold.
Clipping only shortens those distances. Thus the sum of distances
over changed labels costs at most twice the shifted gap.

Condition on the outcome and all uniforms except Uᵢ. Both thresholds
are fixed. The old distance integrated over disagreement is exactly
(Tᵢ − T'ᵢ)²/2. This proves the first inequality of (1). Also the
expected Hamming change is Σ E|Tᵢ − T'ᵢ|. In particular its square
is at most 4n E(C' − C).

### Charging partners that move without a split

Fix an outcome and i ≠ j. Let z be the probability that j supplies
the old interior threshold of i but not the new one. Conditional on
all uniforms except Uⱼ, each clipped threshold as a function of Uⱼ
is a slope-one ramp between two constant pieces, possibly degenerate.
Indeed the spanning time is the earlier of the time without j and
the maximum of j's arrival and the spanning time with j forced.
Clipping and translating to i's scale preserve the form.

On the event charged to z the old threshold is Uⱼ plus a constant,
and the new one takes one of at most two constant values. Thus the
mass charged with distance at most s is at most 4s. With s = z/8
the integral of squared distance on that event is at least z³/128.
For fixed i these events are disjoint over j. Repeat in reverse
to charge the gains. The absolute difference in probabilities is
at most the larger of the lost and gained masses. Summing gives
the second inequality of (1).

## A stronger test than the rank of a random subset

Let R contain i when Uᵢ < pᵢ. Write D for the minimum expected
symmetric difference from R to a random basis **required to have
marginals p**. All couplings are allowed. Set

    V = Σ Var Tᵢ = 2C − Σ pᵢ².

The identity follows by integrating Uᵢ up to its independent threshold,
whose mean is pᵢ. Then

    V/2 ≤ D ≤ Σ E|Tᵢ − pᵢ| ≤ √(nV).                           (2)

The calibrated choice gives the upper bound. For any competitor Z,
the expected excess of U(Z) over U(R) is at least V/2. Subtract
the zero-mean difference p(Z) − p(R). The remaining excess counts
|Uᵢ − pᵢ| on disagreements, proving the lower bound.

Thus linear D forces linearly many disjoint frequent synthetic
partners. Indeed a linear sum of mean absolute threshold deviations
implies a positive fraction with constant deviation. Apply the
[light-row lemma](PIVOTAL_GRAPH.md#light-rows-have-concentrated-thresholds).
Its proof uses only unit-length intervals and monotone spanning
probabilities, with no bound on absolute offsets. Symmetry and row
sums at most one give the matching. Conversely if V = o(n), the
calibrated reference itself repairs independent sampling with o(n)
expected bit changes while preserving all marginals.

**Strict separation.** Take m pairs in order, with at most j choices
in the first j pairs and total rank m. Set all marginals to 1/2.
Every prefix quota is tight in expectation, so every admissible
basis law takes exactly one per pair almost surely. Independent
rounding gives zero or two in half the pairs on average. Thus
D = m/2, attained by taking the smaller uniform in each pair.
Offsets decreasing by one per pair give q = 1 on each pair.

Yet ordinary expected rank deficit is O(√m). In fact scanning the
pairs and rejecting excess at each quota discards the maximum
positive prefix surplus. This is optimal since each surplus is an
unavoidable lower bound. Its expectation is O(√m) by the L²
martingale maximal inequality on the centred pair counts. Expected
sample size equals rank. Here one can even check the frequent pairs
against the real order. Since the real answer takes one per pair,
each pair's winner is the cheaper one.

## Consequence for hard priors

If linear comparisons fail, add (n/2 − C)/n to the bounded statistics
in [hard splits](HARD_SPLITS.md#choosing-a-single-hard-sequence)
with positive coefficient. Use its split argument for **exact**
ordered splits. The new statistic is continuous and adds over
pieces before normalising. Its total drift is nonpositive by (1).
The record construction still gives unbounded rates since the
potential stays between constant multiples of n. The tangent argument
therefore forces E(C' − C) = o(n) for any O(n)-comparison experiment
and any exact ordered split it supplies. One may stop before solving
the children, by the same inequality applied to the later disclosures.

In particular on this sequence the calibrated synthetic winner set
changes by o(n) expected bits and only o(n) directed pairs in
expectation change probability by any fixed positive amount. Either
the marginals admit the small repair in (2) along a subsequence, or
there is a linear matching of frequent partners. In the latter case
all but o(n) in expectation must remain frequent at half the threshold
even after **comparing the entire matching** and recalibrating. This
applies to any fixed number of adaptive rounds by taking their joint
transcript. If a split is exact only on the support of the prior,
verify the assembled answer by [batch extrema](../../THEORY.md#verification-and-sampling)
and sort on failure, which has probability zero. A split separates only o(n) of those pairs on average.

This does not show that the synthetic partner of a label is its
partner in the true order. Converting persistence after the actual
comparisons into a contradiction, or exploiting small calibrated
repair at all scales, remains open. The exact split qualification
matters because the calibration prices need not be uniformly bounded.

## Checks

[Calibrated.lean](../../LinearMatroid/Calibrated.lean) checks the offset
compression arithmetic, threshold premium, cancellation, cubic
charge and aggregate bill. The optimisation, ramp argument and
hard-prior construction are written proofs.
[Exact integration](../../scripts/check_calibrated.py) partitions half-integer
shift examples by the half containing each uniform and the permutation
of the residual uniforms. It checks both inequalities, symmetric
partner probabilities, cost identities and marginal calibration
over 46,848 cells in three experiments. On three direct-sum pairs,
price one member of each pair at 1/2 and the other at zero, then
reverse all prices with probability 1/2, starting from equal prices.
The threshold energy is 1 and the cost increase is 1/4, attaining
the factor four in (1).
