# Five passes recover the minority scale

[Permanent commitments](RETIRE_VOTES.md) now give both bounds for arbitrary frequencies.

[Sparse sampling stages](IRREGULAR_VOTE.md) extend the solver volume bound to unequal frequencies, where [plain repetition fails](../lower-bounds/IRREGULAR_BIAS.md).

Take a family of matroids on subsets of m keys in a common unknown
strict order. Each row contains at most one occurrence of each key.
Suppose each key occurs in q rows. Let cᵢ be its number of wins and

    k = Σ min(cᵢ,q−cᵢ).

We can forecast **all occurrence bits** with at most 31k expected
mistakes, paying exactly 5m ordinary solver volume and no other
comparisons. This holds on each fixed order without knowing k.
The [single pass](BINARY_ROWS.md#near-agreement) had a bound
2√(qmk). The new bound is independent of the number of rows.

Moreover we can recover every row basis exactly with expected

    O(m + √(mk)) ordinary volume and O(m + √(mk)) extra comparisons.

The old [volume bound](COUNT_BANDS.md) pays for all qm occurrences
under the square root. A linear ordinary solver would now give
linear comparisons whenever k = O(m), even if every key occurs
an enormous number of times. With the [current ordinary
solver](../general/FUTURE_TREES.md), multiply by H log₂(2H),
H = 1+log* m. The hidden order and all true row answers are fixed
throughout. Randomness belongs to the algorithm.

## The earliest of three errors

More generally fix any target bit per key. Sample a row so each
key is present with probability p > 0. Write pK for the expected
number of original row decisions disagreeing with the targets.
We claim **at most 30K expected wrong target bits**.

One pass draws independent rows until every key is seen. In each
row contract previously committed winners and delete previously
committed losers. Solve on the fresh keys and keep these decisions
forever. Each key costs one occurrence. One may skip draws lacking
fresh keys by conditioning on a fresh visit. Use the unskipped
draws as a clock for analysis.

Let e_t be expected wrong commitments through t draws. Given a
history with w mistakes, new mistakes cost at most pK + pw in
expectation. Indeed [spill](../prediction/BATCH_SPILL.md) charges
changed fresh decisions to the forced decisions disagreeing with
the original row. Bound those by the row's own errors on old
keys plus old mistakes present. Add original errors on fresh keys.
Consequently e_t + K ≤ K(1+p)^t, starting at t = 0, and the next
draw adds at most pK(1+p)^t expected mistakes.

Run five independent passes and take the majority at each key.
Fix three passes. If all three err on a key, one of them committed
its error first, allowing ties. Charge a distinguished pass for
every fresh mistake at draw t+1 for which the other two passes
had not visited that key through draw t. Given the distinguished
pass, the probability of this latter event for each such key is
(1−p)^(2t). We never need independence between different keys.
The expected charge to that pass is at most

    Σ_{t≥0} pK [(1+p)(1−p)²]^t ≤ K,

since (1+p)(1−p)² ≤ 1−p. Sum over three possible first passes
and ten triples. Majority failure implies some triple failed,
proving the claim. All passes terminate almost surely.

For uniform sampling from q-regular rows and majority targets,
K = k/q. Using the final bit on every occurrence costs k errors
at the true targets and at most q more per wrong target. This
also bounds the absolute count error for the endpoint forecast.
In particular k ≤ qm/(31·65536) suffices for the target error of
[halving](HALF_COUNTS.md), with volume at most qm/2 when q ≥ 10.
That observation alone does not cover arbitrary repair children.

## Repair a bit forecast while keeping the rows

For this step **regularity is unnecessary**. Suppose a given
per-occurrence forecast makes b bit errors. Exact recovery costs
O(√(mb)) expected ordinary volume and O(m + √(mb)) expected extra
comparisons. The forecast may vary across occurrences of a key.

Use the [two thinning paths](ROOT_REPAIR.md#a-transformation-between-two-problems)
on the actual row direct sum. Within a key put predicted winners
before predicted losers. This tie change is free because different
occurrences of that key lie in distinct rows. Split into at most
two virtual keys for the two roles. The argument starts directly
at a mask with b errors. **Omit** the symmetric-copy replacement
used there to handle arbitrary aggregate count forecasts.

Every residual of the paths is formed by restrictions, contractions
and possibly duality. These distribute over the row sum. Thus every
volume leaf is still a batch with at most one occurrence per key
in each row. The path estimates at depths i,j on either ascent
arrow give expected active keys at most 2m/2^(i+j) and expected
filtered volume at most 6b. For actual positive sizes u,V apply
[count bands](COUNT_BANDS.md) to that leaf. Both the ordinary
volume and extra comparisons are O(√(uV)), since
log₂³(2+x) = O(√x) for x ≥ 1. Empty leaves cost zero.
Cauchy–Schwarz and the geometric sums give O(√(mb)). Filters
and bottom sorts take O(m + √(mb)) extra comparisons as in
the path proof. This use of row structure needs a bit forecast.
An aggregate count with small error need not locate the mistakes.

Finally condition on the forecast from five passes and use
E√b ≤ √(31k). No parameter selection uses the realised error.

## Scope

The five-pass argument needs a common inclusion probability,
which may come from a nonuniform distribution over rows. For
irregular multiplicities the target-bit theorem still applies
when that distribution exists, but charging errors back to all
occurrences requires their individual multiplicities. The exact
recovery result above assumes equal multiplicities. The open
structural problem is to produce similarly accurate local votes
without a row presentation.

[Lean](../../LinearMatroid/RowVote.lean) checks the finite-horizon
charge recurrence, contraction factor and union-bound arithmetic.
The independence argument, transfer to row minors and exact repair
are written proofs.

[Regional voting](../prediction/REGION_VOTES.md) allows multiple
votes per row for one region with different weights and arbitrary
positive region sizes satisfying a capped coverage condition.
