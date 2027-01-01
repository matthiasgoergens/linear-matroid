# Sort the quotas in each column independently

[Fixed sampling](UNIFORM_HALF.md#a-fixed-subcollection-can-fail-at-high-rank) can fail on a family of
matroids of rank proportional to the ground size. On exactly that
family a different deterministic operation gives an error of at
most **one at every key on every order**. It works for variable
quotas too.

## The family

There are t rows of matroids on the same m keys. Each has total
capacity R ≤ m. Fix a family of sets A, possibly exponentially
many. In each row put a quota c(A) between a public minimum l(A)
and R on the number chosen from A. Quota R disables the constraint.
Assume

    |A ∩ B| + R ≤ l(A) + l(B)       for all distinct A,B,
    |E − A| + l(A) ≥ R              for every A.

All combinations of columns are legal. Indeed for a feasible I
of size less than R, at most one set A is tight. Two would need
at least R elements by the first inequality. To augment from a
larger feasible J, take a new element outside that tight set if
present. J has more elements outside it. The second inequality
also lets us extend I up to R.

The [high-rank counterexample](UNIFORM_HALF.md#a-fixed-subcollection-can-fail-at-high-rank)
takes m = 16k, R = 8k, sets of size 8k intersecting in at most 6k
and l(A) = 7k. Any fixed subcollection can incur total error
Ω(mt) after doubling on some order, even with arbitrary integer
multipliers in place of sampling.

## One relevant column per order

Let P be the first R keys. At most one A has |P∩A| > l(A), by
the intersection bound. If none exists, every row takes P.
Otherwise all rows can ignore every quota except that of A.

To check this, first consider a row with c(A) < |P∩A|. In the
problem with only this quota and total capacity R take the first
c(A) members of A and the first R−c(A) nonmembers. This is the
single-quota optimum and is tight on A. If it violated another
quota, its size would exceed R by the intersection bound. Thus it
is feasible for the original row and still optimal. If c(A) is
larger or equal then P itself works. In particular for any key
its winning bit is monotone in c(A), increasing weakly inside and
decreasing weakly outside. This reasoning uses P only in the proof.

## Recombine before sampling

Sort the t entries of **each quota column** independently, all
ascending. Read across to get t new matroids. For every strict
key order the vector of total winning counts is unchanged. Indeed
only one column can matter, and its multiset of entries is unchanged.
In each key's column of winning bits we now have either a prefix
or a suffix of ones.

Take just rows 2,4,6,… of this new list. Doubling the new counts
misses each true count by at most one. This is a single integer
submodular helper for [halving](HALF_COUNTS.md) with at most half
the original occurrences. The uniform guarantee survives even when
orders are chosen after seeing it. In the binary quota example the
operation just replaces each cap frequency by its floor half
in ⌊t/2⌋ new rows. The new rows need not be among the original ones.

More generally take every qth row. The rescaled counts are within
q−1 per key, since an interval of l consecutive rows contains
either ⌊l/q⌋ or ⌈l/q⌉ multiples of q. This gives the following
exact reduction with no comparisons outside the ordinary calls.
At scales q = b^(k−1), …, b, 1 with b = ⌈t^(1/k)⌉, solve each
subbatch as one symmetric-copy task. The first costs at most mb.
If the preceding multiplier was bq, both estimates of a true
count are within bq−1 and q−1 of it respectively. The new count
in q units therefore lies within b+1 of b times the old count.
Contract and delete the known prefixes and tails as in
[grid repair](GRID_RANK.md#a-local-test). Each later solve costs
at most 2m(b+1) copies. At q = 1 the exact totals
[decode](COUNT_REPAIR.md#from-counts-to-answers) all original rows.
Total volume is O(km⌈t^(1/k)⌉).

For this class one can also solve the problem directly. Select P
by linear comparison selection, identify A if it exists, then
multiselect the required cuts within A and outside A. Recursing on
the middle requested cut gives O(m log₂(2+t)) comparisons. With
only one enabled quota value per column the cost is O(m).
The point of recombination is that it gives a single rounded
submodular function, with no input comparisons or prior.

[Lean](../../LinearMatroid/FlatScale.lean) checks the exclusion
inequality for nested prefixes and the binary quota rounding bound.
The matroid and recombination proofs are in prose.
[Finite tests](../../scripts/check_flat_scale.py) check 26,880
orders and quota lists with three disjoint sets.
