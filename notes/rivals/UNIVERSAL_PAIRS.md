# Pair almost two entire bases before seeing prices

[Log prices](LOG_PRICES.md) give the sharp Θ(√k) loss for perfect pairings across k chains and a block predictor with the same dependence on k.

[Partial pairings after comparisons](IDEAL_RIVALS.md) work on every matroid,
require opposite shores and avoid all known comparisons. At fixed
coverage below one the cost is O(√log d) per unit of ideal slack.

[Multiscale matching](FULL_PAIRS.md) pairs the two shores completely
with O(log^(3/2)(2d)) expected splits per unit of slack on any matroid.

[Perfect pairings after comparisons](../cuts/IDEAL_MATCHING.md) avoid all known
comparisons over real or complex representations if either shore may
supply both ends. A related prediction bound holds for all matroids.

Let B and C be bases of any matroid. Put X = B − C, Y = C − B,
d = |X| = |Y| > 0. For a set A define

    s(A) = 2r(A) − |B ∩ A| − |C ∩ A|.

**Theorem.** For any 1 ≤ m ≤ d there is one distribution on
matchings of exactly m pairs from X to Y such that for every A,

    E # pairs split by A ≤ O(√ln(2d)) · m/(d−m+1) · s(A).       (1)

The law depends only on the matroid and the two bases. In particular
one can pair any fixed fraction less than one with loss O(√log d).
This factor is sharp even on binary matroids. We do not know if the
same asymptotic factor works for perfect matchings.

The [earlier graph](SLACK_GRAPH.md) pays a constant per unit of slack
but guarantees mass only up to an independent rounding loss, which can
be sublinear. Here one may prescribe the two shores, and every draw
has the requested size. The pairs need not be exchanges.

## Why this helps paired sampling

Take two disjoint bases covering the ground. Then s(A) = 2r(A) − |A|.
For **any** fixed price order, writing Pⱼ for its first j labels,

    E ∑_{pairs xy} |position(x) − position(y)|
      ≤ O(√ln(2d)) · m/(d−m+1) · ∑ⱼ s(Pⱼ).

This just sums (1). In particular on the [flat prefix problem](../pivots/FLAT_PREFIX.md)
with average excess o(d/√log d), almost all labels can be paired at
expected total distance o(d²), by letting the omitted fraction tend to
zero slowly. The same law works for every such order.

Start with B and for each pair independently retain just one of its
ends by a fair coin. Conditional on the matching, the sample count
in A has variance exactly one quarter of the number of split pairs.
Its conditional mean differs from |B ∩ A| by at most half that number.
Thus (1) controls both expected conditional variance and expected
absolute shift of the mean. For a prefix of zero excess the count
is exact almost surely. These estimates concern counts. They do not
ensure an independent sample or guarantee that comparing the partners
determines their membership.

## A matching at a given distance

Contract B ∩ C and delete everything outside B ∪ C. X and Y are now
complementary bases. Both slacks can only decrease on tracing A to
the minor. Indeed r(A ∪ (B ∩ C)) ≤ r(A) + |(B ∩ C) − A|.

Fix any distribution on sets A. Write D(x,y) for the probability
that A splits x,y and S for E s(A). Let b be the maximum size of
a matching with D(x,y) < t, where 0 < t ≤ 1. We prove

    (d−b)t ≤ O(√ln(2d)) S.                                     (2)

Take a vertex cover Z of those short pairs of size b by bipartite
matching duality. Assume b < d. Put h = ceil(64 ln(2d)) and draw
k = ceil(2h/t) independent masks. Every pair outside the cover
across X,Y differs on at least h sampled masks with probability
at least 1−d² exp(−h/4), by a binomial tail bound and union bound.
Fix a successful list with total slack F ≤ 2kS by averaging.

We use two changes to [stopped mask prices](../cuts/STOPPED_PRICES.md).
Check whether **any pair** has lost too many of its separating masks,
instead of bounding how many prices freeze globally. Also give each
exceptional vertex its own Gaussian score. This second change pays
exactly one unit per exception.

### The comparison

Start each mask price at L = 4. Label scores are sums of incident
mask prices plus initially zero individual scores. Over T steps use
the same reference as before, adding one common centred normal of
variance h/(2T) to X per step. At a regular step

* add independent centred normal increments of variance 1/T to each
  unfrozen price, freezing prices at their first nonpositive value,
* add independent centred normal increments of variance h/(2T) to
  the individual scores in Z.

Use fresh independent increments throughout. For each cross pair
outside Z designate h separating masks. If before a step any such
pair has fewer than h/2 designated masks live, switch permanently to
fresh reference steps, freezing all individual scores and prices.

Conditional on the past, the variance of each cross difference is at
least h/(2T), either from the individual scores or from live masks.
Within shores the reference differences vanish. The [Gaussian
comparison](../cuts/GAUSSIAN_CUT.md#a-comparison-principle-for-matroid-bases)
applied with an independent reference suffix at each step gives
expected maximum basis score at least that of the reference process.

Put a = √h/(2√π), the expected positive part of the final reference
increment. Subtract L times the sum of sampled mask ranks. Playing
X or Y according to the reference sign gives a lower bound

    ad − LF/2.

Each pre-drawn mask walk has probability at most exp(−8) of reaching
zero by the [exponential martingale estimate](../cuts/STOPPED_PRICES.md).
The pre-drawn walks are independent. A switch requires at least h/2
of some designated list to hit zero, hence has probability at most

    d² 2^h exp(−4h) ≤ 1/(2d).

The mask contributions have expected excess at most o(1) as T tends
to infinity by the overshoot argument. Each individual score contributes
at most its positive part. Its expected positive part is at most a
by conditioning on the switch time, which depends only on mask walks.
The fallback costs at most ad conditionally on switching. This yields

    ad − LF/2 ≤ ab + a/2.

Since d−b is a positive integer, a(d−b) ≤ LF. Substitution proves
(2). The same proof without exceptions on an arbitrary cut of
connectivity K uses its two extreme bases, or applies (2) directly
to their differences. In particular if all cross pairs have D ≥ t,
then Kt ≤ O(√ln(2n)) times the sum of their expected slacks. Using
this in the [score grid proof](../cuts/STOPPED_PRICES.md#from-an-extreme-cut-to-local-answers)
removes the factor √ln(16/t) in its fractional prediction bound.

## One law for all cuts

Let Q be the right side of (2) with an absolute constant making it
valid. Take t just above Q/(d−m+1). There must be a matching of size
at least m below t, since otherwise d−b ≥ d−m+1. For t > 1 this is
automatic. Trim to m and let t decrease to the threshold. Finiteness
gives a matching of total D cost at most mQ/(d−m+1), including Q = 0.

That cost is the expected number of split pairs for the given mask
law. In the finite game with matchings as rows and masks as columns,
subtract the right side of (1) from each column's split count. Against
every column mixture some row has nonpositive mean. Finite minimax
gives one row mixture with nonpositive mean in every column, proving
(1). A linear program minimising the common factor uses integer
coefficients and requires no price comparisons.

## Sharpness

Use the [affine binary matroid and uniform hyperplanes](../cuts/STOPPED_PRICES.md#why-the-square-root-cannot-disappear)
on 2d labels and its complementary bases. Each mask has s(A) of
order d/√log d, yet any fixed pair is separated with probability
greater than 1/2. Every law on m pairs therefore has some mask with
expected split count at least m/2. This proves sharpness for any
fixed fraction in (0,1). Already on eight labels every mask in this
family has s(A) = 2 and splits a given pair with probability 4/7.
The factor must be at least 2m/7, attained for m = 3,4 in the
[finite check](../../scripts/check_universal_pairs.py).

[Lean](../../LinearMatroid/UniversalPairs.lean) checks the charge for
exceptions, the response to a weighted family given the threshold
inequality, the interchange of the two sums and the single-pair
variance calculation. The Gaussian estimates, matching duality and
minimax are written proofs. The finite check finds distributions by
numerical LP and verifies all cut constraints with exact fractions.
