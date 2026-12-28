# An additive error bound over every field

**Update.** [Zeros-first refinement](ZERO_FIRST.md) proves the additive
bound and K ≤ 2s for every matroid. It orders equal-count signatures
with zeros first, reversing the previous bit convention.

Fix any number of subsets Aᵢ of the ground set, called masks. Suppose
G is the greedy basis for the unknown weight order, with ties resolved.
We guess that G fills each Aᵢ to rank. The total error of these guesses is

    F = ∑ᵢ (r(Aᵢ) − |G ∩ Aᵢ|).

Group labels by their membership signatures. Process signatures with
more ones first, breaking ties lexicographically, ones first, using
**any fixed priority on the bits**. Keep the true order within each
signature. Let H be the resulting greedy basis.

**Theorem.** For every matroid representable over any field,

    |G − H| ≤ F.

This includes binary matroids. No representation is required as input.
Each cell needs one ordinary optimisation on its restriction after
contracting earlier cells. There are no weight comparisons between cells.
Two parallel elements with signatures 10 and 01 show sharpness when
the second is cheaper.

The proof gives a stronger certificate inside each layer. Both sides
of the disagreement can be partitioned into matched batches, one
per mask. Every batch is a feasible simultaneous exchange from the
prediction, with all arrivals inside the mask and all departures outside.

## Isolating one layer

First reorder stably by decreasing number of ones. For Dⱼ the labels
with at least j ones, this costs at most L = ∑ⱼ (r(Dⱼ) − |G ∩ Dⱼ|)
misses, by successively promoting D₁, D₂, … . A stable promotion
preserves old winners in the promoted set and adds only winners
there, filling it to rank.

In the layer with j ones, contract all higher layers and delete all
lower ones. Use local ranks and restrict the masks to this layer. Put

    s = ∑ᵢ r(Aᵢ) − j r(E).

This is the sum of mask slacks at **every** basis in this layer.
Across layers the s values sum to at most F − L. Indeed the local
ranks of a given mask sum to at most its rank by diminishing returns,
and the terms j r(E) sum to ∑ⱼ r(Dⱼ) by telescoping. Thus it suffices
to prove a bound of s within each layer.

In fact we can sort the signatures in a layer by decreasing score

    W(S) = ∑_{i ∈ S} wᵢ

for any integer bit weights that distinguish the signatures. Powers
of two give the claimed rule. We can take the weights positive and
pairwise distinct by scaling, perturbing and adding a common constant.
These changes preserve the order since all signatures have size j.

## A matrix of disagreements

In the layer contract the common winners and delete common losers.
Both greedy answers survive with the common part removed, since each
already satisfies the fixings. Contracting a nonloop lowers the j
incident mask ranks by one and total rank by one. Deleting a noncoloop
cannot raise any rank. Hence the new s is at most the old one.

Write X for the original winners left and Y for the predicted winners
left. They are disjoint bases covering the residual ground set, each
of size d. We may assume d positive. Express X in coordinates of Y,
giving an invertible matrix M with rows y and columns x. Write R and C
for the signatures of a row and column respectively.

A nonzero entry requires y earlier than x in the prediction scan,
since x lost there. Zero out all entries with R = C, obtaining N.
**N is still invertible.** Each column has had a combination of
earlier same-cell Y columns subtracted. Those labels were earlier
also in the original order, where they lost. They lie in the span
of strictly earlier X columns. The operation is therefore a unit
triangular change of basis in original X order. This is the
[shared-direction argument](FOUR_MASKS.md#extracting-directions-shared-with-earlier-cells).

Now N is supported only where W(R) > W(C). For bit i let Nᵢ be N
zeroed out except where i belongs to C but not R. This rectangle
agrees with M. Projecting away the coordinate vectors in Y ∩ Aᵢ gives

    rank Nᵢ = r(Aᵢ) − |Y ∩ Aᵢ|.

We must show that these ranks sum to at least d. Covering the nonzero
entries by rectangles alone would not prove this, since overlaps
could change rank.

## Interpolation counts the overlaps

Work over the rational function field in t over the given field.
Put uᵢ = t^(−wᵢ) and P_S(z) = ∏_{i ∈ S} (uᵢ − z). The uᵢ are
distinct, even in characteristic two. The leading coefficients of
P_R and P_C agree. Interpolate their difference, of degree less
than j, at the j nodes indexed by C and evaluate at zero. This gives

    1 − t^(W(R)−W(C)) = ∑_{i ∈ C} [P_R(uᵢ)/P_R(0)] L_{C,i}(0),

where L_{C,i}(z) = ∏_{h ∈ C−{i}} (z−uₕ)/(uᵢ−uₕ).
Indeed P_C vanishes at every node, and P_C(0)/P_R(0) is the indicated
power of t. The empty-signature case has both sides zero.

Multiply by N[y,x]. In term i the row factor vanishes when i belongs
to R, and the column factor is taken as zero when i is absent from C.
Hence the matrix on the right is a sum of diagonal row and column
scalings of the Nᵢ. Its rank is at most ∑ᵢ rank Nᵢ. Extension of the
field preserves all original ranks by the minor criterion.

On the left every nonzero entry of N is multiplied by one minus a
**strictly positive** power of t. The resulting matrix has polynomial
entries and constant matrix N. Its determinant has nonzero constant
coefficient det N. Thus it has rank d, proving d ≤ s. Only this
polynomial matrix is evaluated at zero. The individual rational
functions on the right can have poles there.

## An exchange certificate

Expand the nonzero determinant of the sum by multilinearity in the
columns, assigning each column to one summand. Some assignment has
nonzero determinant. Expand that determinant by the groups of columns
(Laplace expansion). Some partition of the rows gives a nonzero
product of square minors, one from each corresponding summand.

Consequently X and Y admit partitions Xᵢ and Yᵢ of equal respective
batch sizes with Xᵢ inside Aᵢ, Yᵢ outside Aᵢ and M[Yᵢ,Xᵢ] invertible.
Diagonal scalings cannot rescue a singular minor, and Nᵢ agrees with
M on the rectangle. Thus Y − Yᵢ + Xᵢ is a basis for every i. Restore
the common winners to lift these exchanges to the layer. This is an
individual guarantee for each batch starting from the prediction.
It makes no assertion about arbitrary unions of batches.

## Consequences for comparison algorithms

* Two orders agreeing within each cell of a layer have answers at
  distance at most 2s. Both are within s of the same lexicographic
  prediction. In particular the [maximum cell cut](LOCAL_CUT.md)
  satisfies K ≤ 2s by promoting opposite sides. The
  [boundary examples](MASK_REFINE.md#the-constant-two-is-sharp-for-arbitrary-cell-orders)
  approach equality.
* For arbitrary masks, any ordering of cells within layers costs at
  most L + 2(F − L) misses relative to the true answer. This extends
  the real and complex projection bound to all fields.
* On any minor-closed representable class, it suffices to prepare
  masks and solve their cells in expected linear comparisons on each
  instance with expected F ≤ n/24. Use the lexicographic prediction
  and [fresh square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
  Bounded cell size suffices for the local solves. Finding such masks
  in general is still open. The result also leaves the additive
  inequality for nonrepresentable matroids open.

## Verification

[Lean](../../LinearMatroid/MaskInterpolation.lean) proves the scalar
interpolation identity for lists of arbitrary length over a field,
linearity, dependence only on node values, and vanishing at roots.
The functional is evaluation at zero by recursive divided differences.
Linearity and locality give the displayed linear combination by
expanding the sampled function in node indicators. The matrix,
determinant, matroid and comparison arguments are written proofs.
[The binary check](../../scripts/check_mask_interpolation.py) exercises the
triangular reduction and the stronger exchange certificate.
