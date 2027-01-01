# Retire unanimous keys and pay once for the scans

[Two corrections](QUOTA_CORNERS.md) also handle shared hidden quotas with a dimension-dependent cost.

Let ordinary matroid rows share a strict order on m keys, at most
one occurrence per key per row. Write dᵢ for a key's multiplicity,
cᵢ for its number of greedy wins and k = Σ min(cᵢ,dᵢ−cᵢ).

**Theorem.** All row bases can be recovered exactly with

    O(m + √(mk)) ordinary solver volume,
    O(m + √(mk)) extra comparisons,

in expectation on each fixed input, without knowing k. There is
no regularity hypothesis or bound on the number of rows. This
removes the double logarithm from [irregular voting](IRREGULAR_VOTE.md).
A linear ordinary solver would give linear comparisons whenever
k = O(m). With [the current general bound](../general/FUTURE_TREES.md)
one can multiply by H log₂(2H), H = 1+log* m. This is a reduction,
and still permits a full ordinary solve on a single row.

The old algorithm repeatedly scanned keys with many appearances.
We now remove a key as soon as a sufficiently large sample agrees.
A removal can be wrong. Both its own error and the damage to
later votes have to be charged before the final exact repair.

## Algorithm

Use the [same samples](IRREGULAR_VOTE.md#the-schedule-and-the-initial-sample).
Build an increasing list of exponents starting at zero, moving
from t to s = t + max(1,⌊t/16⌋), until reaching S ≥ 3 log₂(2+m).
Visit the list backwards. At t sample each row independently at
rate p = 2^(−t), independently across stages. A row always means
its current minor. Keep even loops and coloops of live keys, so
their original multiplicities are unchanged.

1. Solve the sample **exactly**, as detailed below.
2. For t > 0 consider every live key of exposure λᵢ = pdᵢ ≥ 64(t+1).
   If it appears and all its sampled votes agree, commit that bit
   on every occurrence. Simultaneously contract committed winners
   and delete committed losers throughout the batch. These keys
   never participate in another intermediate solve.
3. At t = 0 the sample is the whole remaining batch. Forecast the
   original bits by the committed bits and these final live votes.
   Use [bit repair](ROW_VOTE.md#repair-a-bit-forecast-while-keeping-the-rows)
   once on the **original** batch. This last step ensures exactness.

## A fixed target while the rows change

For analysis fix each key's original majority bit, breaking ties
publicly. Write P for the number of current live votes differing
from these targets, and W for the total multiplicity of already
committed keys whose bit differs from target. Initially P = k and
W = 0. Track Q = 2P + W.

Condition on the history just before taking a fresh sample. For
a live key abbreviate its degree by d and number of contrary live
votes by r. Committing the target removes r discrepancies and can
spill at most r onto surviving keys. Committing the opposite bit
removes r, can spill at most d−r, and increases W by d. These
charges add for the entire simultaneous batch by the
[spill inequality](../prediction/BATCH_SPILL.md). Thus the latter
commitment contributes at most 3d−4r to the increase of Q.

Only r < 3d/4 can cost anything. In this case a wrong commitment
needs at least one sampled contrary vote and no sampled agreeing
vote. The rows for these two events are disjoint. The conditional
probability is at most pr exp(−p(d−r)), so the expected positive
charge is at most

    3λ exp(−λ/4) r ≤ 2^(−t−2) r.

For the inequality the coefficient decreases above 4. At 64(t+1)
use exp(1) ≥ 2 and 192(t+1) 2^(t+2) ≤ 2^(16(t+1)).
Sum over keys. Expected Q grows by a factor at most 1+2^(−t−2)
per stage. Since the increments sum to at most 1/2, expected Q
never exceeds 4k. For instance expand the product and dominate
it by the geometric series with ratio 1/2.

Consequently the final forecast has expected bit error at most
k + E(P+W) ≤ 5k by the triangle inequality through the fixed
targets. The final repair fits both budgets by Jensen.

## Exact sample solves on changing minors

At the initial stage use the [verified first pass](IRREGULAR_VOTE.md#the-schedule-and-the-initial-sample),
sorting and finishing on verification failure. Failure requires
sampling a minority occurrence, so the expected fallback cost is
O(√(mk)). For subsequent estimates analyse a process continuing
from true sample answers even on that event. Actual continuation
cost is bounded by this unconditional cost.

For a jump s = t+j to t, the sample at s was solved **before**
that stage's commitments. For each surviving key present there,
temporarily predict its bit in the t-sample by a uniformly chosen
incident vote from that earlier sample. For other live keys split
the new sample occurrences into fragments of size at most 2^j,
using full fragments and at most one remainder per key. Run the
[lossy pass](IRREGULAR_VOTE.md#a-deliberately-lossy-pass) followed
by exact bit repair of the t-sample. Temporary predictions are
discarded after the solve.

Let K count target discrepancies of true votes in the t-sample,
and W₀ the mass of wrong temporary predictions supplied by the
s-sample. Then E K ≤ 2pk by the bound on P just before t.
Also **E W₀ ≤ 2pk**, despite the change of minor. To see this,
condition just before sampling at s. Draw the earlier vote for
each seen key whether or not it survives. Conditional on presence,
that vote is uniform among the d earlier incidences, so differs
from target with probability r/d at that time. Dropping the survival
indicator can only increase the charge. The new sample is independent
and contributes pd occurrences in expectation. Sum pr using P
just before s. Conditioning on survival instead could bias the vote.

The lossy pass therefore has expected error at most 8 · 64^j pk.
As 6j ≤ t/2+6, this is O(2^(−t/2) k). The square-root portions
of the repair bills sum to O(√(mk)) by Jensen and geometric decay.
Initial fragment counts still sum to O(m) in expectation by the
[absence estimate](IRREGULAR_VOTE.md#one-jump-between-exact-samples):
again drop the survival indicator. This pays for all lossy passes.

## Why the scan terms sum too

At each repair there is also a linear charge for the distinct
live keys **present** in the sample. Count these visits.

* For each key, exposures below one contribute at most two
  expected visits since they at least double between stages.
* Exposures from one to below 64(t+1) contribute O(1) visits per
  key. Indeed at a jump from s to t with t ≥ 1024 the multiplier
  2^⌊t/16⌋ already exceeds 64(t+1). Once exposure reaches one the
  next such jump leaves this middle range. Smaller exponents give
  at most 1024 more visits.
* At high exposure count the first high stage of each key once.
  Every further visit requires surviving the preceding high stage.
  At that preceding exponent t, conditional on its starting state,
  a high key survives only if absent or if a contrary vote was
  sampled. Summing gives an expected survivor count at most

      m exp(−64(t+1)) + min(m, 2pk)

  after averaging, using E P ≤ 2k. The first terms sum to O(m).
  The second terms are at most √(2mpk) and sum to O(√(mk)).
  No independence across keys is needed.

This accounts for every intermediate scan. It matters that we
repair only a sample of the current minor until the last stage.

## More than one occurrence per row

Split the occurrences of each physical key into public groups,
each meeting a row at most once. Use the groups as virtual keys
in a common order respecting all within-row tie breaks. Such a
partition always exists by grouping the first, second, and so on
occurrences of a key within each row. This uses
M = Σᵢ maxⱼ aᵢⱼ groups for multiplicities aᵢⱼ. Comparisons on
virtual keys cost at most one physical comparison. The theorem
applies with M and the sum of **group** minority masses, which
is at most the physical minority mass. Other consistent public
groupings may reduce the minority term. With a single connected
row this splitting alone can still cost its full volume.

[Lean](../../LinearMatroid/RetireVotes.lean) verifies the potential
update, probability charge arithmetic, exponential slack, cumulative
growth and final error inequality. The sampling, scan and matroid
reductions are written proofs.
