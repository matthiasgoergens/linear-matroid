# A perfect pairing that avoids known comparisons

[Permanent splits](../rivals/IDEAL_SPLIT.md) give perfect opposite-shore pairings using only unknown comparisons with O(log³(2d)) loss on all ideals of any matroid.

[Freezing the cover](../rivals/CORE_RIVALS.md) improves the cost of partial pairing after comparisons to O(√log(2d) · m/(d−m+1)), with √k in place of √log(2d) for k chains of ideals.

[Partial pairings after comparisons](../rivals/IDEAL_RIVALS.md) work on every matroid,
require opposite shores and avoid all known comparisons. At fixed
coverage below one the cost is O(√log d) per unit of ideal slack.

[Multiscale matching](../rivals/FULL_PAIRS.md) pairs the two shores completely
with O(log^(3/2)(2d)) expected splits per unit of slack on any matroid.

[Three chains](../exchanges/EXCHANGE_GRID.md) show why common winners matter.
With d missed winners only about 2√d disjoint possible exchanges
may join the two sets of disagreements. This is sharp for the
three-chain construction.

Take a partial order P of known comparisons, cheaper first. Its ideals
are the sets that could be prefixes. Write B,C for greedy answers on
two extensions of P, and D = B △ C. Define

    s(A) = 2r(A) − |B ∩ A| − |C ∩ A|.

**Perfect pairing theorem.** For a real or complex representable matroid
there is a distribution on perfect matchings of D with both properties

* Every pair is incomparable in P.
* For every ideal A, the expected number of split pairs is at most 2s(A).

In particular take P empty and two arbitrary bases, putting each first
in its own order. This pairs all disagreements before seeing any
prices. One may instead take P to be every comparison common to two
given orders. Then each pair reverses between the two orders, with
the cut guarantee on their common prefixes and all other P-ideals.

**The tradeoff.** Pairs may be inside either shore of the disagreement.
The [universal partial pairing](../rivals/UNIVERSAL_PAIRS.md) requires opposite
shores, works on all matroids and pays a square-root logarithm at fixed
coverage. The [ordinary inversion matching](../exchanges/INVERSION_MATCH.md) pairs
opposite shores perfectly but does not give this cut estimate.

For two complementary bases and empty P, flipping a fair coin inside
each drawn pair gives a sample of exactly half the labels with

    E |sample ∩ A| = |A|/2,
    Var |sample ∩ A| ≤ r(A) − |A|/2.

The conditional mean is fixed, and only split pairs contribute variance,
each 1/4. The sample need not be independent in the matroid.

## Predict without any more comparisons

Let A be a random ideal whose law is available, and assume every
incomparable pair is separated with probability at least t > 0.
For a fixed basis X put f(X) = E[r(A) − |X ∩ A|]. Keep the mask law
fixed when scoring each X. Given just P, choose a compatible answer H
minimising f by free search. For **every** compatible true optimum G,

    |G − H| ≤ 4 f(G)/t                            over the reals or complexes,
    |G − H| ≤ O(√ln(2n)) f(G)/t                   for arbitrary matroids.   (1)

The first bound follows by taking B = G, C = H. Draw the ideal
independently of the matching. Every pair costs at least t in
expectation, while the total is at most 2(f(G)+f(H)). In fact it
suffices to cover the pairs of labels whose order reverses between
the two witnessing orders when P contains all their common comparisons.

Thus an expected linear preparation giving expected f(G)/t ≤ n/96
on every minor in the representable case suffices for [exact linear
comparisons](../repair/SQUARE_REPAIR.md). Required minors and duals stay
representable. No representation is needed by the predictor. We have
not proved the preparation exists. This criterion covers incomparable
pairs. [Range covers](../boundaries/RANGE_CUBE.md) allow a smaller graph of possible
exchanges and cuts that need not be ideals.

## Proof of perfect pairing

Contract common winners and delete common losers. The induced orders
still give the two complementary bases, and the sum of their slacks
on the trace of any ideal cannot increase. Indeed adjoining the common
winners before contracting them raises rank by at most the number of
them outside the ideal. Use the induced comparisons on D. The empty
case is immediate.

Apply [matrix balancing](MASK_REFINE.md#balancing-inside-cells) with
one change. Allow positive column scalings and adding an arbitrary
multiple of column x to column y whenever x precedes y in P. These
operations preserve all ideal ranks. They preserve both scans because
every prefix of either order is an ideal. Here are details to clarify
the limiting argument.

For a representation V minimise, in the sense of taking an infimum,

    log det(VV*) − log |det V_B| − log |det V_C|

under these operations. Row normalisation leaves the objective
unchanged. With orthonormal rows both determinants have modulus at
most one. Along a minimising sequence their product stays bounded
away from zero. A subsequence has a limit U with orthonormal rows
and both bases intact. Ideal ranks can only drop. Every fixed allowed
operation on the limit still has objective at least the infimum by
continuity. Normalising rows commutes with column operations up to
an invertible change of row coordinates.

Write K = U*U. Differentiating a single log scaling gives 2Kₓₓ−1 = 0.
In an allowed shear neither basis determinant changes. Indeed if y
is in the basis, x is spanned by the earlier basis columns in that
scan. This persists at the limit since the earlier basis columns
stay independent and the prefix rank cannot increase. The derivative
of the first term gives 2 Re Kₓᵧ = 0, and imaginary shears give the
imaginary part as well. Thus comparable pairs have Kₓᵧ = 0.

Give each unordered edge xy weight 4|Kₓᵧ|². Since K is a projection,
its off-diagonal squared row sum is 1/2 − 1/4 = 1/4. All weighted
degrees are one. For **any** subset S, four times the sum of λ(1−λ)
over the nonzero eigenvalues of the principal submatrix K_S is the
cut weight, by taking the trace of K_S − K_S².

* For an ideal S, at most r(S) eigenvalues are nonzero. They lie
  in [0,1] and sum to |S|/2. Using λ(1−λ) ≤ 1−λ bounds the weight
  by 4r(S) − 2|S| = 2s(S) in the reduced matroid.
* For any odd S their sum is half-integral with fractional part 1/2.
  The sum of λ(1−λ) is at least 1/4. Indeed move mass between
  fractional entries towards the endpoints until only one remains.
  Concavity lets us do so without increasing the sum. Thus every
  odd cut has weight at least one, even if S is not an ideal.

By Edmonds' perfect matching polytope theorem these edge weights
are the marginals of a distribution of perfect matchings. Zero
edges can be omitted. The law can also be found by a finite LP
over allowed matchings with the stated ideal bounds alone.

### No complementary pair of answers is necessary

The same result on the entire ground holds whenever a mixture of
compatible answers gives every label marginal 1/2. Use twice the
mixture average of log absolute basis determinants in the objective
instead of the two logs. Every positive-mass determinant stays
nonzero and every column contributes exactly one to the derivative
of the subtracted term. The cut bound is 4r(A) − 2|A|. This handles
[balanced uncertainty without complementary answers](PAIR_OVERLAP.md)
for representable instances.

More generally for marginals p, the same argument yields a graph
with degrees 4pₓ(1−pₓ) and cut weights at most 4(r(A)−p(A)) on
ideals. Its total edge mass is twice the sum of membership variances.
The graph need not give a perfect matching. In particular when the
ideals separate incomparables at rate t, the variance sum is at most
2 E[r(A)−p(A)]/t.

## Arbitrary matroids in (1)

Put cₓ = Pr[x ∈ A]. A comparable pair has separation probability
exactly |cₓ−cᵧ| by the ideal property. Use decreasing score buckets
of width w < t/2 with a uniform random grid shift. Inside a bucket
comparability, including equality, is an equivalence relation. Indeed
two successive comparable steps have total separation less than 2w,
so the endpoints must be comparable by the triangle inequality.
Each class is therefore a known chain.

Let N be the direct sum of bucket minors, contracting all earlier
buckets in each. As in the [score grid argument](STOPPED_PRICES.md#from-an-extreme-cut-to-local-answers),
moving to N costs expected at most f(X)/w missed winners for a scan
giving X. For G and H use the same grid. Inside N, use all the chain
classes as blocks. Since the two orders agree on each block, their
N answers differ by at most 2K misses, where K is the maximum
connectivity in N of a block union, by [local prediction](LOCAL_CUT.md).

For clarity, bound K separately inside each bucket. Let R be a
maximising union there and Kᵢ its connectivity. Promote R and its
complement separately from a c-maximising scan, producing extreme
bases. Their two differences lie on opposite shores. Every cross
pair is separated with probability at least t. Apply the [threshold
matching inequality](../rivals/UNIVERSAL_PAIRS.md#a-matching-at-a-given-distance)
with no short pairs. Summing gives

    t K ≤ C √ln(2n) · (2 f(G) + 2wK),

for an absolute C. Indeed K = ∑ Kᵢ by direct sum. Each extreme
changes at most Kᵢ winners in its bucket and loses at most wKᵢ
score. The original c-maximiser is a basis of N and the sum of
bucket ranks on a mask is at most its original rank. This explains
both terms, even when a mask splits a chain. Choose w a sufficiently
small constant times t/√ln(2n) and absorb the last term. Adding the
two expected moving costs proves (1) since the left side is fixed.

## Sharpness and checks

In the [signed boundary example](MASK_REFINE.md#the-constant-two-is-sharp-for-arbitrary-cell-orders)
on all j-subsets of 2j vertices, take complementary bases of size d
and empty P. Use one mask per vertex, containing labels avoiding it.
Every pair splits on at least two masks. The sum of s(A) is
2jd/(2j−1). Thus any perfect matching law needs a factor at least
2−1/j in front of s(A). This approaches two even over the reals.
For j = 2 this is the graphic matroid of K₄.

The square-root logarithm in the arbitrary case of (1) is also
necessary. Take P empty and the [binary affine masks](STOPPED_PRICES.md#why-the-square-root-cannot-disappear).
All bases have the same f of order n/√log n and t ≥ 1/2, yet any
fixed prediction misses linearly many winners on at least one of two
orders with complementary answers.

[Lean](../../LinearMatroid/IdealMatching.lean) checks the spectral bounds
in rational units and the prediction arithmetic given a matching with
the aggregate bound, as well as the chain step and absorption in the
arbitrary-matroid argument. The matrix argument, matching polytope theorem,
averaging and arbitrary-matroid proof are written mathematics.
[Finite checks](../../scripts/check_ideal_matching.py) search by LP and verify
the resulting laws using exact fractions on every ideal, including
the sharp factor 3/2 for K₄.
