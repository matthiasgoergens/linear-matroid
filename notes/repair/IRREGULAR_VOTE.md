# Correct votes at a sparse sequence of sampling rates

**Update.** [Retiring unanimous keys](RETIRE_VOTES.md) removes the double logarithm for arbitrary frequencies.

Take ordinary matroid rows on subsets of m keys, with one occurrence
per participating key per row. Write dᵢ for the number of occurrences
and cᵢ for the number of greedy wins of key i. Put

    k = Σ min(cᵢ,dᵢ−cᵢ).

**Theorem.** Without knowing k or requiring equal frequencies, all
row bases can be recovered exactly, in expectation on every order, for

    O(m + √(mk)) ordinary solver volume,
    O(m log₂ log₂(4+m) + √(mk)) extra comparisons.

A single key can occur arbitrarily often. With a bounded number
of bounded-ratio frequency bands, even arbitrarily far apart, the
extra comparisons drop to O(m + √(mk)). For general frequencies this
version pays for repeated scans. In particular this is
a reduction in solver volume, not an unconditional linear algorithm.

[Five votes](ROW_VOTE.md) suffice for equal frequencies. With
unequal frequencies [even unlimited repetition can fail](../lower-bounds/IRREGULAR_BIAS.md).
We use the **bit repair** part of that result, valid without
regularity. On m keys a forecast with b wrong occurrence bits
costs O(√(mb)) expected volume and O(m + √(mb)) extra comparisons
to correct. All forecasts below concern actual individual bits.

## A deliberately lossy pass

Fix a batch, an arbitrary target bit per key, and let K count
incidences whose original row decision differs from target.
Initialise with some predictions already committed, of total
mass W₀ contrary to target, counting occurrences. Uncommitted
keys can be partitioned arbitrarily into fragments of size at
most D = 2^j. Each fragment carries its original key and target.
We claim a forecast costing at most twice the initial number of
fragments in expectation, with expected bit error at most

    2 · 64^j (K + W₀).

There are no other comparisons. A fragment is just a set of row
incidences sharing a prediction. A row still contains at most one
occurrence of its original key.

At caps r = D,D/2,...,2 draw ⌈3N/r⌉ independent uniform rows
with replacement, padding the N rows by empties so N ≥ D.
At each draw force all already committed decisions of that row
by contraction or deletion. Solve on the fresh keys, committing
each returned decision on its entire fragment. After the draws
split each surviving fragment larger than r/2 into two fragments
of size at most r/2. At cap one visit every row once.

A fragment larger than r/2 misses its phase with probability at
most exp(−3/2) < 1/4. Give it two units of credit. A hit spends
one, and a miss requires four for the children, costing at most
two in expectation. Smaller fragments can carry their two units
forward. The last phase spends one per surviving singleton.

Let W be the committed mass contrary to target. At any draw the
expected number of fresh mistakes given the history is at most
(K+W)/N. Indeed [spill](../prediction/BATCH_SPILL.md) bounds
changed fresh bits by the forced discrepancies from original row
decisions. Charge the original target errors once across fresh
and forced positions, then add the committed target errors.
Each new error commits at most r occurrences. Thus expected K+W
grows by a factor at most (1+r/N) per draw, or exp(4) < 64 per
phase. At cap one the fresh mistakes across all rows total at
most K+W at phase entry, since newly committed singletons never
appear elsewhere. The final bit error is bounded by final K+W.

## One jump between exact samples

For analysis fix the majority targets of the **full** batch,
breaking ties publicly. Use independent Bernoulli row samples at
rates 2^(−s) and 2^(−t), s = t+j > t. The earlier, s-sample is
already solved exactly. The t-sample has rate p = 2^(−t).

For each key present in the earlier sample take its decision
in a uniformly chosen earlier incident row. Commit this forecast
throughout the new sample. For keys absent earlier, split their
new occurrences into fragments of size D = 2^j and a possible
short final fragment. Run the lossy pass, then repair exactly.

Conditional on presence in the earlier sample, the chosen row
is uniform among all incident rows, by symmetry. It is independent
of the new sample. Thus E W₀ ≤ pk, and E K = pk. The new bit
error has expectation at most 4 · 64^j pk.

For a key of degree d let x = d 2^(−s). The expected number of
initial fragments is at most

    exp(−x) [min(1,pd) + x].

Indeed absence has probability at most exp(−x), and splitting
costs at most one for presence plus new multiplicity divided by D.
The two samples need not be nested. Over any strictly decreasing
sequence of integer exponents ending at zero, the sum is O(1)
per key. The x values at least double, so the x exp(−x) terms
sum geometrically on the small side and have a summable tail.
For the first terms, pd is the next x. Before it crosses one,
sum pd geometrically, charge one at the crossing, then sum exp(−x).

## The schedule and the initial sample

Build exponents upwards from t = 0 by adding j = max(1,⌊t/16⌋)
until reaching S ≥ 3 log₂(2+m). Run the schedule backwards.
There are O(log log(4+m)) jumps. Since 6j ≤ t/2+6, expected
error before repair at exponent t is O(2^(−t/2) k). Conditional
bit repair and Jensen give total repair volume O(√(mk)), summing
2^(−t/4) over distinct t. Extra comparisons include O(m) per
jump. The preceding fragment bound charges O(m) total volume
for all forecasts.

For the initial sample at exponent S, visit its rows in any
order, forcing earlier commitments on repeat keys and solving
only fresh keys. This costs at most m volume. If no full-batch
minority occurrence was sampled the votes agree and the result
is exact by induction. Verify every proposed row basis for free
structurally and check all required exchange comparisons as one
graph on the m keys, using [first error](../batches/FIRST_ERRORS.md)
at expected linear cost. Conflicting directions imply failure.
On failure sort the keys and finish the entire problem. The
probability is at most min(1,k/(2+m)³), so the fallback costs
O(√(mk)) in expectation. For the jump analysis one may imagine
always continuing from the true initial sample answers. Skipping
that continuation on failure only saves work. No independence
conditional on passing verification is assumed.

## Boundedly many bands

Suppose degrees lie in a fixed number of disjoint intervals
[r,Cr] with C constant. Process them from high to low. For one
band split each target key into at most C fragments of sizes
in [r,2r), merging a short remainder into the last full piece.
Lower keys stay present as background, each of degree below r.
Earlier predictions are forced. Use seven independent passes
as in [five votes](ROW_VOTE.md), retaining majority decisions
only on this band's fragments. Discard background decisions.
Each pass costs O(Cm) volume.

If W is the mass of earlier predictions contrary to the fixed
targets, let e_t count expected wrong new fragments including
background after t draws. With p = r/N (pad N if necessary),

    e_{t+1} − e_t ≤ (k+W)/N + 2p e_t.

Condition here on the earlier predictions. A wrong majority
requires four passes wrong. Charge the earliest of those four,
at draw t+1, only when the other three have missed this target
fragment through t. Its exposure is at least p. The geometric
factor (1+2p)(1−p)³ is at most 1−p. Thus expected wrong target
fragments are at most 4 binom(7,4)(k+W)/r. Multiplying by 2r
bounds new wrong mass by 280(k+W). A bounded number of bands
therefore gives O(k) errors before one final bit repair. Constants
here depend on both the ratio and the number of bands.

[Lean](../../LinearMatroid/IrregularVote.lean) checks fragment
credit, one-step growth, initial spill arithmetic and schedule
slack. The random processes and the reductions are written proofs.
