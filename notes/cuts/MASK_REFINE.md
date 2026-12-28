# Random priorities and a constant bound over the reals

[Perfect pairings after comparisons](IDEAL_MATCHING.md) avoid all known
comparisons over real or complex representations if either shore may
supply both ends. A related prediction bound holds for all matroids.

**Update.** [Zeros-first refinement](ZERO_FIRST.md) proves the additive
bound and K ≤ 2s for every matroid. It orders equal-count signatures
with zeros first, reversing the previous bit convention.

**Update.** [Mask interpolation](MASK_INTERPOLATION.md) gives the additive
bound for any number of masks in fixed lexicographic priority over every
field, and a factor of two for arbitrary interleavings within a layer.

**Update.** [Gaussian comparison](GAUSSIAN_CUT.md) gives a square-root
logarithmic factor for arbitrary matroids using local cut prediction.

Keep the [mask layers notation](MASK_LAYERS.md). Each of k masks
Aᵢ is a guess that the unknown optimum basis G fills it to rank.
F is their total slack. Ordering labels by decreasing number of
memberships costs at most L misses. The unweighted rank saving is
S = F − L. A cell consists of all labels with the same membership
vector. Solve each cell in the restriction after contracting all
earlier cells. This costs comparisons only inside cells.

**Theorem 1.** On every matroid, choose a uniform random permutation
of the k bits and use this lexicographic priority within every layer,
ones first. For each fixed actual order the resulting basis misses
in expectation at most

    L + b(k) S,     b(1) = 0, b(2) = 1/2,
    b(k) = 2/3 + 1/4 + … + 1/k  for k ≥ 3.

Thus the factor is logarithmic. In particular for four masks the
coefficient is 11/12, giving an additive bound in expectation. Three
masks admit the deterministic bound F for every cell order within
layers.

**Theorem 2.** For real or complex representable matroids, **any**
cell order within layers misses at most L + 2S, regardless of k.
This includes graphic matroids. The proof uses an orthogonal
projection for analysis only. Neither the representation nor any
numerical computation is required by the algorithm.

The stronger bound F for arbitrary within-layer cell orders fails
already for four masks on a graph. For [four masks](FOUR_MASKS.md) fixed lexicographic priority works over any field and for singleton signatures. The general case remains open here.

These improve the prediction criterion in [mask layers](MASK_LAYERS.md).
For example, in the unrestricted comparison conjecture it would suffice
to produce masks with bounded-size cells and expected L + b(k)S at
most n/96 on every rank-at-most-half instance, spending expected O(n)
comparisons. Use fresh priority coins and [prediction repair](../repair/PREDICT.md).
We do not know how to supply such masks in general.

For a bound independent of k on arbitrary matroids when predicting
only small cells, see [random mask prices](MASK_PRICES.md).

## The accounting inside layers

For masks on a matroid of rank r in which every label has exactly j
ones, put

    s = ∑ r(Aᵢ) − jr.

This equals the sum of mask slacks relative to **every** basis. In
particular it is nonnegative. For a partition ordered into slices,
take each slice after contracting its predecessors. For each mask the
sum of its ranks in the slices is at most its original rank. Indeed
contracting all preceding labels only lowers its rank increment
compared with contracting the preceding mask members alone.

Applying this to the count layers, their local s values sum to at
most S, since ∑ j r(layer j) = ∑ r(Dⱼ) by telescoping. We can use
this smaller sum in both theorems. We now work inside one layer.

## A harmonic bound

Expose the most significant bit first. Moving its ones to the front
stably moves the greedy basis by exactly the slack of that mask,
in the distance counting missed winners. Every previously selected
one remains selected, every new winner is a one, and the ones now
fill their rank. Thus the mean cost is s/k.

Inside the two resulting slices discard the exposed bit. Their
budgets sum to at most s. Indeed each remaining mask has at most
its original total rank in the two slices. The subtractions are
(j−1)r(A) on the first slice and j(r−r(A)) on the second, exactly
accounting for the exposed rank r(A). A constant bit does nothing.
This works conditionally at every subsequent split. The same suffix
permutation may be shared across all cells since only the marginal
expectation in each one is needed.

Stop with three bits or fewer. If every signature is identical
the cost is zero. Otherwise on three bits the cells form either
a partition by the unique one, or a partition by the unique zero.
In the first case the sum of the restriction ranks minus r is s.
The original and reordered answers in each cell are both contained
in its greedy restriction answer, since they preserve its internal
order. This alone bounds distance by s for any cell order. Moreover
a cell placed last contributes no new winners, since the set of
predecessors of each member only grows. Each of the three named cells
is last with probability 1/3, counting even empty cells. Summing over
the potential new winners gives 2s/3. In the unique-zero case reverse
the orders and use the dual. Complementing masks too preserves slack
by the dual rank formula. With two bits the partition argument gives
s/2. Adding the charges proves Theorem 1. No intermediate order needs
to be computed.

## A graphic obstruction

On the edges of K₄ give each edge the signature of the two vertices
it avoids. Each of the four masks is a triangle of rank two. All
edges have two ones, so S = 4·2 − 2·3 = 2. Put the path 01,12,23
first in the actual order. Its complement 02,03,13 is another
spanning tree. Choosing that complement first instead loses three
winners, despite preserving every singleton cell order. In contrast
the lexicographic order starts with three edges of a triangle and
takes two of them. Its next choice completes a star. The complement
of a star has rank two, so no true spanning tree is disjoint from it.

## Orthogonal projections

We prove a statement about two orders that agree within each cell,
without assuming that either groups the cells. Write d for their
greedy basis distance. Contract common winners and delete common
losers. The induced greedy answers remain the two residual bases,
by optimality under these fixings. The new ground consists of two
disjoint bases of size d.

The local budget s cannot increase. Deletion of a common loser
preserves total rank. Contracting a common winner lowers total rank
by one and lowers the rank of each of its j masks by one. The
remaining mask ranks cannot increase. Call the resulting budget s'.
We show d/2 ≤ s'. Assume d positive.

### Balancing inside cells

Represent the remaining labels by columns of a full row rank d by 2d
matrix V over the reals or complexes. Permit arbitrary invertible
upper triangular column operations in the common order within each
cell. A label can be scaled and can receive multiples of earlier
labels in its cell. These operations preserve both greedy scans
and the rank of every mask, since masks are unions of cells.

Use the potential

    Φ(V) = log det(V V*) − log |det V_B| − log |det V_C|,

where B,C are the two bases. This is bounded below by zero since
det(V V*) dominates each squared basis determinant by determinant
expansion. Nonsingular changes of row coordinates leave Φ unchanged.
Take a sequence approaching its infimum under the allowed operations.
Normalise rows to be orthonormal at every step. Passing to a convergent
subsequence gives U with UU* = I. Both basis determinants remain
nonzero since their product is bounded away from zero and each is
at most one. Every mask rank at the limit is at most its original
rank by vanishing of the larger minors.

For any fixed allowed operation the potential at the transformed
limit is at least the infimum, by continuity along this sequence.
Thus all first derivatives along allowed operations vanish at U.
Put K = U*U, an orthogonal projection. We claim

    K restricted to each diagonal cell block is I/2.

Scaling a column by exp(t) gives derivative 2Kₓₓ−1, because it
occurs in just one basis. Adding t times an earlier column x to
a later y in the same cell gives derivative 2 Re Kₓᵧ. Neither basis
determinant changes. In each original scan x is spanned by the
basis columns strictly before y, and these span inclusions persist
in the limit since the basis columns stay independent. Thus when y
belongs to the basis the operation adds a combination of its other
columns. In the complex case use imaginary multiples too. The
derivatives of the first term follow by taking the trace of the
first-order change in UU* at the identity. This proves the claim.

### Paying for the off-diagonal mass

For each mask A, let K_A be the principal submatrix. Its eigenvalues
are in [0,1] and its rank is at most r(A) in the reduced matroid.
The identity K² = K gives

    ∑_{x in A, y outside A} |Kₓᵧ|²
      = tr(K_A − K_A²) ≤ r(A) − tr(K_A).

The inequality uses λ(1−λ) ≤ 1−λ for each nonzero eigenvalue.
The right sides sum to s' since each label occurs j times. Every
nonzero off-diagonal entry connects different signatures. Since
they have the same number of ones, some mask contains its row but
not its column. Hence the left sides together pay at least

    ∑_{x ≠ y} |Kₓᵧ|² = tr(K) − 2d/4 = d/2.

This proves Theorem 2. The positivity and compactness steps are
specific to the indicated fields. A binary representation alone
does not supply them.

## The constant two is sharp for arbitrary cell orders

For t ≥ 2 take as labels all t-subsets of 2t vertices. Over the
reals use the signed boundary columns, indexed by (t−1)-subsets.
The column for a set has entry (−1)^i at the face obtained by
dropping the vertex at zero-based position i in increasing order,
and zero elsewhere.

On any m ≥ t vertices the rank is binom(m−1,t−1). The columns
containing one chosen vertex form a basis. Each has a private
coordinate obtained by dropping that vertex. Every other column
is spanned by these, by adjoining the chosen vertex and summing
the signed boundaries of the resulting t-faces with alternating
signs. Every double deletion occurs twice with opposite signs.

Thus the rank r = binom(2t−1,t−1) is half the ground size. For
every set X of columns, the average intersection with the 2t
vertex bases has size |X|/2. This is at most r(X). By the
[matroid partition criterion](../../THEORY.md#two-deterministic-reductions)
the columns split into two bases.

As before each vertex supplies the mask of labels **avoiding** it.
All signatures are distinct with t ones. Each mask has rank
binom(2t−2,t−1) = rt/(2t−1). Hence

    S = 2t · rt/(2t−1) − tr = rt/(2t−1).

Put one basis first in the actual order and the other first in the
cell order. The ratio of misses to S is 2−1/t. This proves sharpness
for the stated guarantee over all orders of cells. It gives no
lower bound against choosing a favourable order. In particular this
family has singleton cells and lexicographic priorities retain
considerably more structure.

## Verification

[MaskRefine.lean](../../LinearMatroid/MaskRefine.lean) checks the rank
budget for a split, the averaging arithmetic, the three-cell count
and directed charging for rational masses. The greedy argument,
random recursion and projection proof above are mathematical proofs.
[The test](../../scripts/check_mask_refine.py) averages over every priority order
on 1,000 small binary and Vámos examples, and checks the K₄ example.
