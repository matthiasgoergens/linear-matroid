# What fraction of the masks separate each pair?

[Log prices](../rivals/LOG_PRICES.md) give the sharp Θ(√k) loss for perfect pairings across k chains and a block predictor with the same dependence on k.

[One distribution on pairs](../rivals/UNIVERSAL_PAIRS.md) matches, for example, 99% of two
disjoint bases while charging every rank slack O(√log n). It also removes
the inverse-separation logarithm from the fractional prediction bound.

Take k subsets Aᵢ of an n-label matroid M. They are guesses that
the true minimum basis G fills those sets to rank. Let

    F(G) = ∑ᵢ (r(Aᵢ) − |G ∩ Aᵢ|).

Partition the labels into blocks. Suppose each pair in different
blocks is separated by at least h masks, 1 ≤ h ≤ k. The masks can
split blocks. No balance or independence is required.

**Theorem.** We can specify one matroid per block using just unweighted
data. For a random choice of these matroids the union Y of the block
optima in true order satisfies on every input

    E |G △ Y| = O(F(G) √(ln(16k/h) / h)).                     (1)

The answer has the right total size. There are no comparisons across
blocks. The only randomness needed in the algorithm is one shifted
grid, which can be enumerated for a prior. All other random prices
below are a proof device.

**Fractional version.** For a random mask A separating each cross-block
pair with probability at least t > 0, put s(G) = E[r(A) − |G ∩ A|].
Use a fresh draw in this definition with G fixed. Then we can get

    E |G △ Y| = O(s(G) √(ln(2n) ln(16/t)) / t).                (2)

In particular for constant t the price per unit of average slack
is **Θ(√log n)** in the worst case, already for singleton blocks in
binary matroids. The lower bound below concerns prediction using
only the local orders. It does not lower-bound unrestricted comparisons.

For (2) take k = ceil(32 ln(2n)/t) independent masks and condition
on h ≥ kt/2. By the binomial lower tail bound and a union bound,
this succeeds with probability at least 1/2. Conditional expected
F(G) is at most 2ks(G). The test uses only the masks.

Thus on every minor, obtaining these masks and solving the blocks
in expected linear comparisons with the right side of (2) sufficiently
small compared with n would suffice for [exact optimisation](../repair/SQUARE_REPAIR.md).
We have not found such a universal construction.

## A cut with no extra logarithm at constant separation

Consider any cut R with cross pairs differing on at least h masks.
Let K = r(R) + r(E − R) − r(E). Take bases B,C with maximum and
minimum R counts respectively, so those counts differ by K. Set

    L = √(2 ln(16k/h)),    a = √h / (2√π),    w = a/(16L).

We claim

    6wK ≤ F(B) + F(C).                                        (3)

The earlier [Gaussian argument](GAUSSIAN_CUT.md) uses the largest
negative excursion among k prices. We can instead stop individual
prices at zero. We only lose the comparison when **more than half
of h** have stopped, regardless of which pairs they separate.

Use the maximum basis score function f on real label scores.
We use its [Gaussian comparison inequality](GAUSSIAN_CUT.md#a-comparison-principle-for-matroid-bases).
At any fixed initial scores the expected maximum after adding a
centred Gaussian vector increases with every pairwise increment
variance, when these variances increase simultaneously.

Start every mask price at L. A label scores the sum of prices of
its masks. Use T steps. The reference step adds one common normal
of variance h/(2T) to all labels of R, zero elsewhere.

* At a regular step add independent centred normals of variance
  1/T to the still live mask prices. Freeze each price that reaches
  zero or below, keeping the overshoot.
* If more than h/2 prices have frozen before a step, use independent
  reference steps instead for the entire remainder. Leave mask
  prices fixed.

The expected final f is at least that of T reference steps from the
same start. Indeed conditional on the past each regular step still
has increment variance at least h/(2T) across R and at least zero
elsewhere. Compare the first j actual steps followed by T−j fresh
reference steps with j−1 actual steps followed by T−j+1 reference
steps. Condition also on the common reference suffix. The Gaussian
inequality applies at the one differing step. Summing proves the claim.

Subtract the baseline L ∑ r(Aᵢ). For the reference process, play B
if the final normal is positive and C otherwise. Its expected positive
part is a. This gives the lower bound

    aK − L(F(B)+F(C))/2.

For the actual process the final mask prices have mean L by conditional
centring. For any basis, each negative price costs at most n times
its overshoot beyond the rank upper bound. Expected total such cost
is o(1) for fixed n,k as T grows, bounded by nk times the expected
maximum absolute value of kT potential increments, of order
√(ln(2kT)/T).

A given price freezes with probability at most exp(−L²/2).
Indeed pre-draw its whole Gaussian walk. For the negative partial
sums Sⱼ, exp(L Sⱼ − j L²/(2T)) is a mean-one martingale. Stop at
the first crossing of L or at T. A crossing contributes at least
exp(L²/2). Markov's inequality on the number frozen now bounds the
probability of switching to reference steps by 2k exp(−L²/2)/h = 1/8.
Conditionally on switching and its time, those remaining steps
contribute at most aK in expectation even if we maximise their
score separately, by the two extreme R counts. Thus the upper bound
is aK/8 + o(1). Let T grow. This proves (3), even with 7w in place
of 6w.

## From an extreme cut to local answers

Give x the score c(x) counting masks containing it. Group scores by
a uniformly shifted grid of width w. Process buckets by decreasing
score, using the true order within each bucket. This is greedy on
the direct sum N of bucket minors, contracting all earlier buckets
in each. Its answer misses at most F(G)/w winners in expectation.
Indeed stably promoting each successive cumulative bucket prefix
costs at most its original slack at G, since preceding promotions
cannot reduce its count. The integral of prefix slack over score
thresholds is max_D c(D) − c(G) ≤ F(G), by greedy. A random grid
samples this integral at density 1/w. A rational width between w/2
and w works just as well for a finite algorithm.

Use a cut R of maximum connectivity K in N among unions of blocks.
Take a score-maximising basis D by greedy in M. It is a basis of N.
In N stably promote R in its defining order, and separately promote
its complement, giving B and C. These attain the two extreme counts.
Each changes at most K winners, and only within buckets in the sense
that exchanged labels can be paired inside their buckets. Hence

    F_N(B), F_N(C) ≤ F_M(G) + wK,

since ranks in N never exceed those in M and D maximises c.
Applying (3) in N gives 2wK ≤ F_M(G). The [local cut algorithm](LOCAL_CUT.md)
on N misses at most K further winners using just one minor per block
and structural padding. Combining the errors gives (1). Allocate padding counts
to blocks in advance, up to their respective unused capacities.
To add j winners inside a block use the union of its matroid with a
uniform rank-j matroid. Its greedy answer keeps the original winners
and adds the first j rejections, since the rank on X becomes
min(|X|,r(X)+j). If the local cut construction works in the dual,
apply this padding there before dualising back.

## Why the square root cannot disappear

Use the [affine binary example](../prediction/AFFINE_ORDER.md) with m = 2d+1,
n = 2^m. Columns are evaluations of all square-free monomials of
degree at most d at binary points. Rank is n/2 and there are two
complementary bases, the lower and upper halves by Hamming weight.
Take singleton blocks. Use a uniform nonzero binary linear form and
an independent fair bit to choose one of its two level sets A.

Every distinct pair is separated with probability 2^(m−1)/(2^m−1).
Each point is included with probability 1/2. Affine invariance reduces
a mask to the last coordinate being zero. Restriction then leaves
the degree-at-most-d evaluation space on 2d variables, whose monomials
are independent by triangular evaluation on subsets. Thus

    r(A) = ∑_{j=0}^d binom(2d,j) = n/4 + binom(2d,d)/2,
    s(G) = binom(2d,d)/2 = Θ(n/√m)   for every basis G.

With no comparisons across singleton blocks we receive identical
information on two orders putting the two complementary bases first
respectively. Any random prediction has expected symmetric difference
at least n/2 on one of them by the triangle inequality.

For (1) take a linear number in m of independent forms and include
both masks for every form. With positive probability all pairs are
separated by at least a quarter of the masks by the same tail bound.
Average slack stays exactly the displayed value for every basis.
This attains the dependence on h for h proportional to k.

[Lean](../../LinearMatroid/StoppedPrices.lean) checks the live distance,
abstract backward comparison induction, overshoot charge and final
absorption in rational units. The Gaussian comparison, probability
estimates, rounding and binary construction are mathematical arguments.
