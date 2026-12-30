# Combining ordinary selection with a scan across blocks

[A sorted sample](../prediction/FLAG_SAMPLE.md) allows hidden blocks of varying sizes and nondecreasing quota fractions. A total defect of n^(1−ε) suffices for exact expected linear comparisons.

[Hidden uniform blocks with outliers](../prediction/UNIFORM_SWEEP.md) allow arbitrary common block size and charge imperfect slices by the worst error of selection.

[Moving thresholds](../prediction/BLOCK_TRAILS.md#recovering-hidden-uniform-blocks-for-free) recover the monotone-density blocks and improve the exponential cost to O(n(1+K)) in that case.

A balanced uniform matroid defeats the [group-size bound](FLAG_LOADS.md)
even though a single selection solves it. We can now use whole uniform
blocks of **arbitrary rank** instead of activating one winner at a time.
The algorithm and the proof can use different partitions. There is
no requirement that different blocks be independent of one another.

Fix a matroid M on n ≥ 1 labels. Use a strict cheap-first order,
with public tie breaks. Write G for the true optimum, r for rank and
d(X) = r(X) − |G ∩ X|. All computation except weight comparisons is free.

A flag here is an ordered partition. In each block contract all earlier
blocks and delete all later ones. We require the resulting slice to be
uniform of rank a on a+b labels. Ranks zero and full are allowed.
Singletons always work. Write aᵢ,bᵢ for a flag's parameters.

## A sufficient condition on the actual order

Suppose there exists such a flag with

* nonincreasing ratios bᵢ/aᵢ, using infinity for rank zero, and
* at most K missing winners in total, meaning
  K = Σᵢ max(0,aᵢ − |G ∩ block i|).

Then **exact optimisation takes expected O(n · 13^(2K)) comparisons**.
This includes K = 0 and allows the number and sizes of the blocks
to grow independently. Neither the flag, the counts nor K are given.
The algorithm needs no promise on other minors.

We also allow violations of the ratio order. For example, many
alternating ratios are affordable when close enough in the cumulative
test below. The precise cost depends on the size of the blocks.

## Choosing a public flag

For positive rational u,v with min(u,v) = 1 define

    φ(X) = v (|X| − r(X)) − u r(X),       B = max_X φ(X).

Use the finite grid of ratios u/v = i/j with 1 ≤ i,j ≤ n. Every
score, including B, depends on the chosen grid point. Give an internal
boundary A (a union of initial blocks) cost min_grid (B − φ(A)).
Give endpoints cost zero. Choose a uniform-slice flag minimising the
maximum boundary cost C. This is an unweighted bottleneck path search
over subsets, testing uniformity by ranks. For analysis define

    E = max_grid max_X (d(X) + φ(X) − B).

At every chosen boundary d(A) ≤ C+E by using its minimising grid
point. Both endpoints have zero deficit. Now use ordinary linear
selection in each block to put its a cheapest members first in
arbitrary order, followed by the rest in arbitrary order. This
uses O(n) comparisons. Every prefix within the block fills its
local rank with local winners. By the [gap inequality](GAP_MERGE.md)
its global deficit is at most the sum of the two bounding deficits.
Run the [audited depth scan](DEPTH_SCAN.md) in the resulting layout.
It is always exact and uses expected O(n · 13^floor(2(C+E)))
comparisons including selection. The scan needs neither G nor E.

The public search can also allow slices from any class with an
unweighted membership test and a uniform linear comparison solver.
In that case list local winners first. The bound only needs zero
local prefix deficit. We use uniform slices below to prove small
C and E from the existence of a favourable *hidden* flag.

## Scoring a hidden flag

Fix any uniform-slice flag for analysis. At one grid point put

    sᵢ = v bᵢ − u aᵢ,       S = Σᵢ max(0,sᵢ).

For the boundary after block j its regret is

    Rⱼ = S − Σ_{i≤j} sᵢ
       = Σ_{i≤j} max(0,−sᵢ) + Σ_{i>j} max(0,sᵢ).

Put H = max_internal j min_grid Rⱼ, default zero. Decreasing ratios
give H = 0 by using a separating ratio at each cut. Ratios outside
the grid at the two extremes require a small qualification. Consecutive
pure rank-zero blocks, or consecutive full-rank blocks, should first
be combined into one such block of each kind. Their combined slice
is still uniform, and this cannot increase K. Now the grid contains
a separator for each internal cut.

**Claim.** C ≤ H and E ≤ K + 2H. Thus bounded H and K suffice.

### One inequality for every set

For X meeting slice i in zᵢ labels, put tᵢ = min(zᵢ,aᵢ). Then
r(X) ≥ Σ tᵢ. Scanning X in block order, contracting the entire
preceding blocks instead of just their portions in X could only
reduce each rank increment. Consequently φ(X) ≤ S. Indeed at
rank tᵢ the slice contribution is nonpositive for zᵢ ≤ aᵢ,
and at most sᵢ otherwise. Hence B ≤ S and the hidden flag itself
witnesses C ≤ H, since its boundary scores are the prefix sums.

For the stronger bound let wᵢ count actual winners in X in slice i,
and eᵢ = max(0,aᵢ − |G ∩ block i|). We have

    v(zᵢ−tᵢ) − u tᵢ + tᵢ − wᵢ ≤ max(0,sᵢ) + eᵢ.

For zᵢ ≤ aᵢ the left side is nonpositive. Otherwise the score
before adding tᵢ−wᵢ is sᵢ − v(aᵢ+bᵢ−zᵢ). Each missing label
can hide at most one winner, so aᵢ−wᵢ ≤ aᵢ+bᵢ−zᵢ+eᵢ.
Use v ≥ 1. Sum and raise the rank from Σ tᵢ to r(X), which
only decreases the left side since its rank coefficient is 1−u−v.
This gives d(X) + φ(X) ≤ S + K.

### Switching the order of the two searches

We know that each internal cut has some cheap slope. We need that
**each slope has some cheap cut**, now allowing the endpoints.
Fix the slope. At every cut either the left sum or the right sum
in the regret formula is at most H. Indeed as u/v increases, u
increases weakly and v decreases weakly. The left sum increases
weakly and the right decreases weakly. At the cut's witness both
are at most H. The endpoint property follows from the empty side.

Move from left to right until including the next block would first
raise the left sum above H. If this never happens use the final cut.
Otherwise the right sum *after* that block is at most H. Place the
block on the side that pays zero for it. The other two sums total
at most 2H, as required. Therefore S ≤ B + 2H, proving the claim.

## What remains on two bases

When the ground partitions into two bases, **the single grid point
u = v = 1 attains every boundary minimum and the maximum for E**.
In particular

    C = min_uniform_flag max_boundary A (2r(A) − |A|),
    E = |L| − r(L).

Indeed at (1,1) every score is nonpositive by independence of the
two colours, and both endpoints have score zero. Raising u only
reduces scores and preserves the empty score. Raising v adds a
multiple of nullity, which is largest on the whole ground, so
no set can get closer to the best score. Finally d(X)+φ(X) at
(1,1) is |L ∩ X|−r(X), maximised at X = L by monotonicity of
rank and nullity. This identifies the exact improvement over
[the loser cover](LOSER_COVER.md) on the two-base reduction.
Whole intervals of large rank excess can now be skipped whenever
the slice admits ordinary selection.

## Separation and limitation

Take the direct sum of U(m,2m) and U(m+1,2m), truncated to rank 2m.
For m ≥ 2 the matroid is connected. Each original part is connected
and the union of their bases becomes a circuit. The two slices are
both U(m,2m), and at most m+1 winners can come from the second part.
Thus K ≤ 1 on **every** order and H = 0. The earlier complete-flag
test has D ≥ m−1, since all sets of size m are independent and any
m−1 losers have rank m−1. The example separates bounds. It also
has a direct solution by laminar quotas.

The new test still has a substantial gap. For m successive
pairs in a staircase (prefix quota i
on the first i pairs), take all labels of the last m/2 pairs first
in the weight order, with m even. Those labels form a basis. At
u = v = 1 the maximum B is zero since the ground splits into two
bases. The first m/2 pairs have score zero and deficit m/2, so
E ≥ m/2. The [nested solver](../heaps/DIRECT.md) handles this example.
A universal proof cannot simply assume bounded E.

## Checks

[Lean](../../LinearMatroid/UniformFlags.lean) verifies the scaled local
inequality, the rank adjustment, the cut sweep given the one-sided
bounds, and the final arithmetic. The slope monotonicity application,
matroid construction and composition with the scan are written proofs.
[The checker](../../scripts/check_uniform_flags.py) enumerates all uniform-slice
flags on binary [I₃ | A], checks the bounds against every basis,
and tests the reordered prefix deficits for every strict order.
