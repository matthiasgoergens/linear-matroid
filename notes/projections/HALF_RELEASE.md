# Predict from the excess movement of two bases

[A shared pilot](RELEASE_MENU.md) selects from exponentially many
starting pairs without paying separately for their sample solves.

Choose **any two bases** B and C of an arbitrary matroid. They may
overlap or even coincide. Where they agree we have a guess. Where
they disagree we have no preference. Write b = |B △ C|.

How much information can we get from a small random sample? Put
one unit on each occurrence in B and C, so the starting counts z are
0, 1 or 2. Release each label independently with probability p > 0.
Keep all counts outside the sample fixed. Optimise the sum of two
bases subject to this condition, in a strict cheap-first order. Let
F(S) be the new counts and define

    k(S) = ½ Σᵢ |F(S)ᵢ − zᵢ|,       K(p) = E k(S),
    excess(p) = K(p)/p² − b/2.

**Theorem.** For each fixed p, one exact sample solve on 2|S|
occurrences and expected O_p(n) additional comparisons give a
prediction of the entire minimum basis G with expected Hamming error
at most **excess(p)**. When B and C partition the ground set, the
bound improves to

    (1+2p)/3 · excess(p).                                      (1)

These are worst-input expectations. We need no information about the
sample distribution of k to run the algorithm. All auxiliary rank
computations are free. The prediction need not be a basis.

The subtraction matters. For example on disjoint parallel pairs use
one member in each basis. A unit moves exactly when both members are
released. Then K(p) = p²n/2 and we get every decision right, however
small p is. The sample alone generally leaves most pairs untouched.

## Why this is an excess

At p = 1 the optimal counts are 2 on G and 0 elsewhere. Thus
excess(1) counts exactly the labels where B and C agree and are
both wrong. Moreover **excess(p) is nonincreasing in p**.

Use the [two-copy union](HALF_ELIMINATION.md#one-solve-on-the-exterior).
To fix a count, contract that many copies and delete the rest, using
public copy order. Refreezing i moves exactly |F(S)ᵢ−zᵢ| units, all
in one direction at i and the opposite direction elsewhere. Indeed
if we need fewer copies of i, delete the last winning copies one
at a time. Each deletion preserves all other winners and brings in
one replacement by greedy sensitivity. It cannot reduce rank since
the desired count is feasible. The copies are symmetric, so we may
delete unused copies of i first. To increase the count, apply the
dual argument or force the first missing copies successively by
contraction. Finally the optimum already has the desired count and
imposing the remaining constraints changes nothing.

Consequently 0 ≤ k(S)−k(S−i) ≤ |F(S)ᵢ−zᵢ| by the triangle inequality
and the change at i itself. Differentiate the finite product
expectation one coin at a time to get

    p K'(p) = E Σ over i in S of (k(S)−k(S−i)) ≤ 2K(p).

This proves the claim. It also explains why the guaranteed error
cannot be smaller than zero. The theorem effectively fills in the
disagreements, charging only the shared mistakes and the increase
in excess from thinning.

## Count the remaining conflicts

At F(S) draw an arrow from a donor to a cheaper feasible recipient
as in [face width](FACE_WIDTH.md). The relation is transitive and
there are no internal sample arrows. Let H be the frozen labels
incident to an arrow touching S. These are exactly the labels that
change the answer when released alone, by the single-exchange criterion.
Find H by two batches of [set extrema](../../THEORY.md#verification-and-sampling).
Let U be the other frozen labels and e the number of arrows inside U.
Write h = |H|, u = |U| and c = (1−p)/p. Then

    E h = c E number of changed labels ≤ 2c K(p),
    E e = c² E number of undo pairs ≤ c² K(p).                  (2)

For the first identity flip the one label's coin. If its count agrees
with z after release, the new optimum was already feasible before.

For the second, adapt [mutual release](../certificates/MUTUAL_RELEASE.md)
to a whole label with two copies. Call sampled labels x,y an undo pair
when F(S−x) = F(S−y) ≠ F(S). The common value is optimal with both
frozen, since it meets both constraints. Conversely an arrow between
two members of U means neither single release changes the answer
but the double release does. These conditions are equivalent because
the only possible new improving exchange after two individually
ineffective releases is between those two labels. The bottom sample
has c² times the probability of the top one.

Undo pairs form a matching even when a single label can move two
units. The common change from refreezing x or y must be supported
on x and y alone. Indeed refreezing x changes every other count
weakly in the opposite direction to x, and likewise for y. Both
counts change, so their directions are opposite and every third
count stays fixed. Thus x determines y and both count as changed.
This proves (2).

## Decode using the neutral labels

Learn all arrows inside U by [graph correction](../batches/BUCKET_GRAPH.md),
guessing no improvements. On pairs admitting both transfers ask the
comparison directly, since each such pair costs one arrow. Expected
cost is O_p(n) by (2) and concavity, or just the linear bound in n+e.
Take a maximum antichain T in U by free computation. Then A = S ∪ T
is an antichain. Run the [opposite rounding](FACE_WIDTH.md#width-pays-for-mistakes)
on A. To see that the proof works at arbitrary rank r, let b' count
the ones in F(S). There are n−r−b'/2 zeros, so the same rank identity
gives

    errors ≤ r + (n−r−b'/2) − |A| = h + u − |T| − b'/2.

Removing one endpoint per arrow leaves an antichain, so u−|T| ≤ e.
Also b' ≥ b−2k(S). By (2),

    E errors ≤ (2c+c²+1) K(p) − b/2 = excess(p).

When b = n we can do better. Partition U into |T| chains by Dilworth.
Each chain of length j contributes j(j−1)/2 ≥ 2j−3 arrows by
transitivity. Thus 3|T| ≥ 2u−e. Substituting u = n−|S|−h gives

    6 errors + n + 2|S| ≤ 6k(S) + 4h + 2e.

Take expectations and use 6+8c+2c² = 2(1+2p)/p² to obtain (1).

## An exact sample size

Choose a uniformly random s-subset for 2 ≤ s ≤ n. Write Kⱼ for the
mean movement on a uniform j-subset. Replace the excess by

    n(n−1) Kₛ / (s(s−1)) − b/2.

Both error bounds still hold, using p = s/n in (1). The comparison
overhead is expected linear for s = Ω(n), or whenever this new
excess is O(n). The exact child has deterministic size 2s.

Indeed removing a uniform member from a j-subset leaves a uniform
(j−1)-subset. By the refreezing bound the mean loss is at most
2Kⱼ/j. Thus Kⱼ/(j(j−1)) is nonincreasing from j = 2 onwards.
Put g = Kₛ/(s(s−1)) and d = n−s. Double counting one addition or
two unordered additions as in (2) gives

    E h ≤ 2d Kₛ₊₁/(s+1) ≤ 2sd g,
    E e ≤ d(d−1) Kₛ₊₂/((s+1)(s+2)) ≤ d(d−1) g.

Omit a term if there are too few labels left. The ratios are just
the numbers of enlarged subsets divided by the number of s-subsets.
Substitute in the same decoder bounds, using

    s(s−1) + 2sd + d(d−1) = n(n−1),
    3s(s−1) + 4sd + d(d−1) = (n+2s)(n−1).

In particular a large excess at one fixed size rules out every
smaller size for that pair under this sufficient test.

## Paying for the sample

Here is a sufficient target for arbitrary matroids, including the
recursive cost. Choose B,C in expected linear comparisons on each
input so that at p = 1/16 the expected excess, averaging also over
the choice of B,C, is at most 0.06n. One may instead use the improved
bound (1) whenever the two bases partition the ground set.

Use this prediction at every node of [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
with both repair rates 2/7. The expected total size of exact children,
including the sample, is at most

    (2p + 4/7 + 5·0.06)n = (279/280)n.

As in square repair the tree generated with mathematical answers has
summable expected mass. Even a sample larger than its parent causes
no problem. Exact answers on this almost surely finite tree justify
the execution in dependency order. The overall comparison cost would
therefore be expected linear. The same calculation works with
s = floor(n/16) and the fixed-size hypothesis for n ≥ 32, sorting
smaller instances directly.

**Open step.** We have no general way to choose such a pair. For
example on a balanced uniform matroid with complementary starting
bases, the sample takes both copies of its cheaper half, up to one
split. Then K(p) is about pn/2, much too large. Selection solves
that input directly. A useful pair strategy should be allowed to
settle such blocks first.

## Verification

[Lean](../../LinearMatroid/HalfRelease.lean) checks the four-sample
equivalence under persistence, support and matching under the
one-direction change property, the chain inequality and the main
error calculations, including the fixed-size coefficients and child budget. The sensitivity argument, differentiation,
probability summation, decoding and overall recurrence are written
proofs using the linked results.

[Exhaustive check](../../scripts/check_half_release.py) tests all 497
labelled matroids of sizes one through five, 5,303 starting count
vectors and 163,184 samples. It checks the matching and pointwise
decoder bound, and both sampling identities and prediction bounds
with exact integer masses at p = 1/4. It also checks the layer identities,
movement inequality and fixed-size bounds for every applicable size.
