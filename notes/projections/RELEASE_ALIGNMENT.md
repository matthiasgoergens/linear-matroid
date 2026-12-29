# Which price windows can a small release reach?

[Random singleton pivots](RANDOM_ROWS.md) give exact optimisation in expected
linear comparisons for bounded average gaps on both original orientations.

Fix a reference basis B of rank r. Write W for the minimum basis,
with a strict price order. For a release J ⊆ B let F(J) be the free
winners after contracting B − J. Let Uₕ be the union of F(J) over
all releases of size at most h. Every report belongs to W.

Here is a sufficient condition for Uₕ to be large. It uses just one
number per price cut. The algorithm needs **none** of those numbers.

At rank k let Pₖ be the cheap prefix ending at the kth winner, with
P₀ empty. Let

    wₖ = min { rank(Pₖ ∪ E) − k : E ⊆ B, |E| = k }.

So wₖ measures how close the cheap flat is to one spanned by k
reference rows. The next losers do not change it. Minimising sets
need not be nested, or even known to the algorithm.

**Window theorem.** Among winners k+1 through k+h, at least
h − wₖ belong to Uₕ, for 0 ≤ k ≤ r−h. One release suffices for
these hits. Consequently

    h |Uₕ| ≥ Σ_{k=0}^{r−h} (h − wₖ)₊.

Sum instead over disjoint windows to avoid the factor h. For
example, if wₖ ≤ 1 at all cuts, the [two-row algorithm](TABLE_ROUTE.md)
certifies at least half the winners in expected O(n) comparisons.
Use the first singleton and then pairs for odd r. It never learns
the price order or the pairs of rows witnessing those hits.

For general fixed h the [small-release reduction](SMOOTH_COLOURS.md)
gives a sufficient condition for linear comparisons on arbitrary
matroids. On every two-base instance, choose B in expected linear
comparisons so that the expected number of cuts with wₖ < h is
at least δr for some fixed δ > 0, or make compensating progress
with other sound decisions. Indeed each such cut contributes at
least one in the sum. This condition is open. For a uniform matroid
with all rows dearer than the other basis, wₖ = min(k,r−k), so
one must use a better reference or another step such as selection.

## Proof and an exact test

Write C = B − J. At any price prefix P,

    |F(J) ∩ P| = rank(C ∪ P) − |C|.                            (1)

This is greedy in the contraction. Shrinking C preserves every free
winner by diminishing returns. In particular F(J) ⊆ W.

Take E attaining wₖ. Extend it inside B to a set C of size r−h
that spans together with Pₖ₊ₕ. Indeed Pₖ₊ₕ already has rank k+h,
so at most r−k−h further rows suffice after including E. Pad with
arbitrary rows. By (1) all h reports occur by Pₖ₊ₕ. At most wₖ
occur by Pₖ since contracting C is stronger than contracting E.
This proves the claim. A winner occurs in at most h such windows.

In fact the maximum number caught by **one** release of at most h
in the interval from P to Q, for any nested price prefixes, is

    max over C ⊆ B, |C| = r−h of rank(Q ∪ C) − rank(P ∪ C).

This follows by subtracting (1) and enlarging the release to size h.
It gives an unweighted test once P,Q are known. It can exceed the
window guarantee because it can use directions specific to Q.

## A random release measures the same gap

The [release path](RANK_PATH.md) of a uniform shuffle of B orders W
by first appearance. Its prefixes can be predictable without being
price prefixes. Here is a quantitative distinction.

Let C be a uniform t-subset of B and J its complement. Put

    v = E |F(J) ∩ Pₖ| − k(r−t)/r.

The subtracted term is the mean for a uniformly shuffled W. For r ≥ 2,

    t(r−t) wₖ / (r(r−1)) ≤ v ≤ wₖ.                            (2)

In particular at a half release, the excess of cheap winners over
a random ordering determines wₖ to within a factor four. With
independent contraction coins of bias p the same bounds hold with
baseline k(1−p) and lower coefficient p(1−p).

**Proof.** Work in N = (M/Pₖ)|B with rank function ρ. Equation (1)
gives v = E ρ(C) − t(r−k)/r. For E attaining wₖ,

    ρ(C) ≤ ρ(E) + |C − E| = wₖ + |C − E|,

giving the upper bound. For the lower bound take any basis D of N
and an independent I in B − D of size wₖ. This is possible since
|B − D| = k. Condition on T = C ∩ I. Extend T to a basis of N
using rows of D. Exactly |T| rows R(T) of D are omitted. Hence

    ρ(C) ≥ |C ∩ D| + |T| − |C ∩ R(T)|.

Conditional on T, each row in D has the same inclusion chance.
Thus the expected last two terms together equal the expected
number of members of I that are in C while one fixed row of D is
out. This gives the coefficient in (2), and likewise for independent
coins. If D is empty the gap is zero.

At t = r−k, the expected number of price winners missing from the
first k releases is therefore k(r−k)/r − v. **Large displacement**
close to the uniform-shuffle baseline makes small releases productive
when the additive shortfall is bounded at many interior cuts.
Normalised displacement alone loses this information.

For example, take independent uniform blocks of size 2b and rank b,
with the b outsiders cheaper than the b rows in each block. Order
the winning blocks consecutively. At block boundaries wₖ = 0.
Yet two independent uniform release paths have almost identical
prefixes for growing b. At a fixed time each block contributes the
cheapest alternatives up to its released count, whose standard
deviation is at most √b. Thus expected disagreement is O(r/√b)
at any fixed time, and o(r) simultaneously by a fixed grid of
release sizes followed by interpolation. At a middle block boundary
the expected number missing from the price prefix is r/4. This also
illustrates why a **bounded** additive shortfall at a positive
fraction of cuts matters. For fixed h ≤ b the union Uₕ contains
exactly h winners per block.

## Finding an aligned path if we want one

For any given B we can choose a release order whose exposed winners
agree with the price order to within d missing winners at **every**
prefix, in O(n log₂(2+r/(d+1))) deterministic comparisons.

Use checkpoints every 2d+1 ranks, including both ends. Find the
corresponding Pₖ by multiselection on rank. For one requested rank
partition at a median price and test the rank through that pivot.
Search only one half for the first crossing, retaining earlier
labels as contractions. This costs linear comparisons. Request the
middle checkpoint first and recurse on the two disjoint price
ranges, paying O(n) per level.

At each checkpoint greedily complete Pₖ with rows scanned in one
fixed public order. The chosen sets Cₖ decrease by inclusion since
each row is tested over Pₖ and all preceding rows. By (1) releasing
B − Cₖ gives exactly the first k winners. Release intervening rows
in any order. At i ≤ k ≤ j between consecutive checkpoints at most
min(k−i,j−k) winners are missing by nesting.

This construction does not identify the winners. Even producing
the schedule can be expensive. For r parallel pairs put one row
of each pair in B and make the other member cheaper. The release
permutation then specifies the permutation of winners. For a
fixed schedule with at most d missing at every prefix, the sum
of absolute displacements from the true winner order is at most
2rd by counting crossings. There are at most

    2^r binom(2rd+r,r) ≤ [2e(2d+1)]^r

such orders by encoding displacement signs and magnitudes. All r!
orders are possible. Under the uniform prior the leaf entropy is
therefore at least r log₂(r/(d+1)) − O(r) bits, also for each
fixed random tape of an always-correct solver. This matches the
comparison rate as r/(d+1) grows on n = 2r. Optimisation itself
takes just one comparison per pair.

## Checks

[ReleaseAlignment.lean](../../LinearMatroid/ReleaseAlignment.lean)
checks the prefix identity in missing-count form, monotonicity,
checkpoint arithmetic, the extension inside B and the two scan
counts proving the window theorem. The averaging, algorithmic
reductions and counting lower bound are written proofs.
[scripts/check_release_alignment.py](../../scripts/check_release_alignment.py)
checks the window, both averages and the prefix identity on all
4,203 labelled matroid, basis and order triples through four labels.
