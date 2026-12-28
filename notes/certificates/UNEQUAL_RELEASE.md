# A surviving fraction of a tiny row sample suffices

Here is a way to use random contraction and deletion at very different
rates. It complements the [quadratic change condition](FREE_ROWS.md).
In particular, almost every decision of the released basis can change.

Fix integers h ≥ 1 and c ≥ 0. On each two-basis input of size 2q choose
a reference basis B in expected O(q) comparisons. Independently release

* each row (member of B) with probability a = 1/j²,
* each outsider with probability t = 1/(c+1).

Solve the released minor, contracting unreleased rows and deleting
unreleased outsiders. Let Y count **released rows that win**.
The sufficient condition is

    E Y ≥ aq/h.                                                  (1)

It suffices to achieve this on all inputs for one sufficiently large
constant j depending only on h,c. **Then arbitrary matroid optimisation
takes expected linear comparisons.** The basis chooser may know j.
Neither the identity of those survivors nor even (1) needs to be
certified by the chooser. We have no general construction of B.

For example, take the direct sum of a balanced uniform problem on
9q/5 labels and q/10 parallel pairs, with q divisible by ten. Take
all the expensive half in the uniform part and the dearer partner
of every pair. Release outsiders with probability 1/2. The pairs
alone ensure (1) for h = 20. For fixed a < 1/2 as q grows, the
uniform part replaces asymptotically its entire sample of rows in
expectation by concentration of the two binomial counts. In total
95% of released rows change in the limit. With equal small rates p
the uniform part alone costs asymptotically 0.9pq changes, too many
for the quadratic criterion with a fixed coefficient as p tends to
zero. These calculations concern this same B. The example itself is
easy by selection.

## Why the imbalance helps

Use F, R, H and L from [the counting lemma](FREE_ROWS.md#a-counting-lemma-with-no-promise).
In brief, F is the lifted optimum. A label is sensitive if releasing it
alone changes F. Keep nonsensitive rows in B ∩ F as R, suspend sensitive
outsiders H, and count residual improving edges from R to unsuspended
labels outside F as L. Put K = E|F − B| = aq − E Y.

Only the mass ratios in the injection change. Toggling an outsider
costs c, toggling a row costs j²−1. In applying the per-column lemma
condition on the sampled outsiders and use only the row coins.
Every residual edge has an unsampled original outsider as its endpoint.
Whenever such an outsider has a sampled improving row neighbour,
the outsider is sensitive. We obtain

    E |R| = q − j² K = E Y / a ≥ q/h,
    E |H| = c K ≤ caq,
    E L ≤ (j²−1) E |H| ≤ cq.

In particular the edge bound is independent of j. Shrinking a makes
the suspension bill arbitrarily small without increasing this bound.
When c = 0 every row in R already wins globally by its cocircuit.

Set d = 2hc, A = 97^(d+1), δ = 1/(4hA). Choose j large enough that

    4hAc ≤ j²,                  j ≥ 1000/δ.

The number g of rows in R with at most d residual improvements has
expectation at least q/(2h), since (d+1)(|R|−g) ≤ L. Run d+1 rounds
of [suspended nominations](FREE_ROWS.md#how-to-turn-the-sparse-rows-into-guesses)
from H on the rows R. If z is the best score, then

    E g ≤ A E |H| + (A−1) E z / 96,       A E |H| ≤ q/(4h).

This gives expected score at least δq, including displacement when
restoring H. The algorithm can simply use all rows of R. It does not
have to find the g low-degree ones.

## Paying for a sample with a linear number of outsiders

The released minor can have Θ(q) labels even as j grows, but expected
rank is only q/j². Run one [sampling filter](../sampling/SAMPLE_CUT.md) at rate
1/j. Solve the filter sample exactly, then solve the surviving restriction
exactly. The first call has expected size at most 2q/j. Conditional on
the released minor the expected survivor count is at most j times its
rank. Thus both calls together cost at most 3q/j in expected size.
Only the two calls recurse.

As in [the equal-rate proof](FREE_ROWS.md#paying-for-the-exact-sample-solve),
the expected total active size in one noisy prediction pass on m labels
is at most 4m/δ, and q never exceeds the current active size. Including
the exact repair calls, expected child mass divided by m is at most

    233/240 + 12/(jδ) < 1.

All other comparisons cost expected O(m) per node with constants
depending on h,c,j. The same finite-expected-mass argument applies.

## Relationship to the earlier target

Under E k ≤ 2Cp²q at equal rates p, fix the outsider rate p and
consider separately releasing a particular row b. Its greedy test
conditions on every cheaper row, every sampled cheaper outsider and
every dearer unreleased row. Thus its survival probability increases
with the row rate. Simply decreasing that rate need not preserve
survival. Instead one can use the equal-rate reduction directly.
The new estimate E L ≤ cq is most useful for fixed outsider rate and
arbitrarily small row rate. The two operating regimes are distinct.

[UnequalRelease.lean](../../LinearMatroid/UnequalRelease.lean) verifies the
row, score and child-size arithmetic after clearing denominators.
[FreeRows.lean](../../LinearMatroid/FreeRows.lean) verifies the mass injection.
The greedy interpretation and probabilistic recursion are written
arguments. [scripts/check_free_rows.py](../../scripts/check_free_rows.py) now checks unequal
rates including t = 1 on binary instances.
