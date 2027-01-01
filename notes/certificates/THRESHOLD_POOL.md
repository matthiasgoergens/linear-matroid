# Two phases suffice for arbitrary hidden blockers

We can remove the last log-log factor in [revalidation](REVALIDATE.md).
The trick is to turn the filter around. Many rows use the **same
small set of cutoff keys**. At each outside key find the largest
cutoffs, keeping the rows that supplied them. If even the last
cutoff beats the key, share the key across all rows.

## Theorem

On n keys in a strict cheap-first order, take at most n matroids
of rank at most d. For analysis remove a hidden set H of h keys.
Call each row's greedy basis after this deletion its clean answer.
Outside e exceptional rows suppose each key occurs in at most b
clean answers. For fixed b,d, write

    J = 1 + log* n,   L = ⌈J log₂(2J)⌉,   P = ⌈L(1+log₂ L)⌉.

We can predict every clean answer with

    expected wrong rows     O(n/P + h + e),
    expected comparisons    O(n + P(h+e)).

This holds on every input. There are **no assumptions** on incidence,
on the number of cheaper blockers per row, or on supplied cutoffs.
Neither H nor the exceptional rows nor their sizes are given.
A wrong answer counts as a whole row. The comparison model permits
arbitrary unweighted search.

For a reference basis in an arbitrary matroid, take one unit row per
fundamental cocircuit, including the basis member. Suppose H avoids
the reference, and outside e exceptions the clean minima are distinct.
Then an **exact** minimum basis takes expected O(n + P(h+e))
comparisons. Indeed these distinct minima win after deleting H by
the cocircuit test. They miss at most e winners there. Restoring H
changes at most h winners, and replacing the true row answers by
predictions changes their union by at most twice the number of
erroneous rows. Apply [mask repair](../repair/SAMPLE_POTENTIAL.md)
with the [general solver](../general/FUTURE_TREES.md). In particular
h+e = O(n/P) suffices for linear comparisons.

Finding such a reference is a separate problem. Even a balanced
uniform matroid can have almost every row nominate the same outsider
at an unfortunate reference. This theorem does not prove the general
linear bound.

## How to store one double sample

Round P up to k¹² for the smallest power of two k ≥ 2 with k¹² ≥ P.
Thus k¹² = O(P). Take a phase with m rows, independent row sampling
rate p and key sampling rate s ≤ 1/k⁴.

Use the [double sample](DOUBLE_SAMPLE.md). On key sample S solve
the union U of the sampled rows, obtaining F, and find C, the keys
winning in U when added individually to S. For each row i let Vᵢ
be U with i included, and Dᵢ the analogous light keys outside C.
The estimates we use are

    E |C| ≤ dpm/s,    E Σ |Dᵢ| ≤ dm/s,    E exposed rows ≤ sh/p.

All expectations in this section condition on the entering requests.
An exposed row receives a blocker in the canonical colouring of the
greedy Vᵢ basis on S. The [stability lemma](REVALIDATE.md#why-a-single-check-covers-an-adaptive-phase)
allows **any superset** of C ∪ Dᵢ as its filter. In an unexposed
row the filtered greedy answer equals the unfiltered one after any
deletions preserving the clean winners.

Compute U on S and C as before at expected cost O(n + Ppm).
For Vᵢ restrict to S ∪ (E − C), then contract F. This has rank
at most d. Learn its **sorted** basis on S − F by one call to
[batched bases](../batches/BATCH_BASES.md) for all rows, costing
expected O_d(n). For each x outside C, each membership x ∈ Dᵢ
is now either structurally known or a test

    x cheaper than yᵢₓ,      yᵢₓ ∈ S.

Indeed a sampled key is decided by membership. An unspanned key
always qualifies and a loop never qualifies. Otherwise the threshold
is the latest member of its fundamental support in the sorted
residual basis. This is precisely the [residual contraction](DOUBLE_SAMPLE.md#computing-all-the-flags).
Do **not** perform all the tests.

For each x take the largest k⁵ threshold occurrences, or all if
shorter. Use infinity for known hits and omit known misses. Ties
between occurrences use public row IDs. Compute these unordered
lists in one [batch selection](../batches/BATCH_SELECTION.md)
whose keys are S plus a sentinel. The number of queries can be n
but the key universe has size u = |S|+1. The expected cost given S
is O(u log₂(2+nk⁵/u)). By concavity and E u ≤ n/k⁴ + 1 this
is O(n) in expectation (k¹² = O(P) and P = O(n) asymptotically).
Find the smallest selected threshold per full list by a batch of
minima, then test it against x. This costs O(n) more.

* If the full list passes, add x to the common pool. It belongs to
  at least k⁵ different Dᵢ.
* Otherwise keep x privately in every selected row. All omitted
  thresholds fail. In particular every actual hit is retained.

Thus the filter is a superset as required. Let c be the resulting
pool size including C. We have

    E c ≤ dpm/s + dm/(s k⁵).

Every nonpool key occurs privately at most k⁵ times. Partition
each row's private keys into arbitrary blocks of k⁶ and one possible
short block.
There are at most n/k full blocks. Both opening and updating
blocks for one pilot winner cost O(k¹¹), within the repair price.
Thus [cached union pilots](CACHE_UNION.md) implement a collision
round with mⱼ active rows and pilot rank rⱼ in expected

    O(n/k + c + mⱼ + P rⱼ)

comparisons. Initialising all blocks costs expected O(n). We cache
the **enlarged** requests throughout the phase. In particular a
pilot always uses the same incidences as the separate row queries.

## Two phases

Put R = n/k¹² + e + h. Use these parameters, with Q the last
collision rate. The last column is an expectation bound proved below.

| phase | row rate p | key rate s | final Q | entering rows M |
|---|---|---|---|---|
| 1 | 1/k¹² | 1/k⁴ | 1/k⁸ | ≤ k¹² R |
| 2 | 1/k⁸ | 1/k⁸ | 1/2 | O(k⁸ R) |

Each phase starts on all original keys and just its open rows.
Restore all pilot deletions and reset the frequency ledger between
phases. In a phase, run [collision sampling](COLLISION_LISTS.md)
at rates p, 2p, …, Q on the enlarged filters. In each round remove
the greedy basis of the union of the sampled active rows. Compute
the remaining greedy answers separately. Provisionally retire rows
touching no key of frequency above 2b in the current and previously
retired lists of this phase. As in [revalidation](REVALIDATE.md#one-phase),
check every retired row on the unfiltered universe at its own
retirement time, with the same pilot deletions. One batch suffices.
Confirm agreements. Everything else goes to phase two, or counts
as an error at the end of phase two.

For clarity let M be expected entering rows, X expected exposed
rows, F expected total pilot removals, M' expected remaining rows.
The [phase bounds](REVALIDATE.md#accounting) with a fresh ledger are

    X ≤ sh/p,
    F = O(pM + Q(e+X) + h),
    M' = O(e + F + X + h/Q).

The proof only needs preservation of the clean answer in unexposed
rows and the simultaneous guarantee for revalidation. Both hold on
enlarging the filter. Confirmed errors cost at most e + bF + 2bh
in expectation per phase. Indeed outside exceptions and rows losing
a clean winner, an incorrect confirmed answer contains a blocker,
and confirmed lists have load at most 2b. Resetting this charge
twice costs only a constant factor.

In phase one X ≤ k⁸h, so F = O(R) and M' = O(k⁸R).
In phase two X ≤ h, hence F and M' are both O(R). This proves
the error bound.

For the costs, pM = O(R) both times. The common pool estimate
gives E c = O(k¹¹R) in both phases, since M/s = O(k¹⁶R)
and pM/s = O(k⁸R). There are O(log k) rounds, so scanning
n/k + c each round costs O(k¹²R) in expectation. The pilot
rank terms cost O(PF). Finally Σ E mⱼ = O(R/p) by the same
collision charge. Explicitly, after round j the expected active
count is O(e+X+F+uⱼ/qⱼ) for expected blocker removals uⱼ at
rate qⱼ. Multiply by the next rate, use Σ uⱼ ≤ h and Σ qⱼ ≤ 2Q,
then add pM. This bounds Σ qⱼ E mⱼ by O(R). All accounting
uses fresh randomness conditionally on earlier answers. Thus
the two phases together cost O(n + P(h+e)) as asserted.

## Checks

[Lean](../../LinearMatroid/ThresholdPool.lean) proves threshold
containment, the one-boundary test, the overflow charge and a
scaled pool inequality. [Revalidation](../../LinearMatroid/Revalidate.lean)
and [the cache](../../LinearMatroid/CacheUnion.lean) cover earlier
local implications. The full probabilistic and complexity proof
above is written mathematics. A [regression](../../scripts/check_threshold_pool.py)
enumerates 128,000 joint samples on random binary families. It
checks the residual thresholds against direct greedy on each
augmented sample and checks four caps including ties and infinities.

[Collision partitions](../projections/COLLISION_PARTITION.md) extend the reference application to hidden bounded blocks with repeated nominations.
