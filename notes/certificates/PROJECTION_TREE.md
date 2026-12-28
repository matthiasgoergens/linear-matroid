# A limit on collecting winners from small row projections

[Sparse binary layers](PROJECTION_LAYERS.md) limit the union of
small projections even when the release limit grows linearly
with n for each fixed degree parameter. The obstruction holds
in both polarities at a fixed reference.

Can the [second-choice trick](SECOND_CHOICE.md) get polynomial
dependence on the number d of cheaper exchanges by taking larger
groups of rows? Here is a limit for a specific strategy. It applies
even to the union of **all** small projections, unlimited comparison
budgets and suspension sets chosen with complete hindsight.

Fix a reference basis B. Suspend a common set H of outsiders.
For each subset S of at most t rows contract B − S and optimise
with all unsuspended outsiders and S. Call the union of free answers
U(H). Count the best score

    max_H (|U(H)| − 12 |H|).

This also bounds the score using penalty 35 from the record argument.
The two-choice method uses t = 2, and its paid set V is contained
in U(H). The score charges for restoring all H together.

**Theorem.** For every height h ≥ 1 and t ≥ 1 there are self-dual
matroids on n = 2q(2^(h+1)−1) labels presented as two disjoint
bases. In both polarities simultaneously, at least half the rows
have at most d = (h+1)q cheaper exchanges, yet the score is at most
q. One can use

* q = 2t over the rationals,
* q = 256t(h+1+⌈log₂ t⌉) over the binary field.

Thus for fixed t the fraction obtainable is at most exponentially
small in d over the rationals and exponentially small in √d over
the binary field. Even polynomial loss in d is impossible for this
score at fixed t. The obstruction concerns a **fixed reference**.
It is no lower bound on general optimisation. In fact the outside
basis is the answer in the displayed order.

## The matrix

Index both the rows and columns of a square matrix A by the nodes
of a complete binary tree of height h, with q indices per node.
Use the matroid [I | A] with reference I. All outside labels A
come first, parents before children. All identity labels follow,
children before parents. Within levels use strict tie-breaking.

Take A invertible and symmetric. Thus the reversed dual with
reference the old outside basis has the same description, up to
sign and within-level order. For node v let D(v) be the indices at
its ancestors and descendants, including v. A column at v is zero
outside D(v). In particular at a leaf at most (h+1)q entries of
each row can be nonzero. There are more than half the nodes at
the leaves.

Require the following local condition. In the q columns at v,
after removing fewer than q/4 of them, **every** set of at most t
rows from D(v) has full row rank. We give the constructions below.

## Why suspension is expensive

Call v damaged if at least q/4 of its columns are suspended.
In any projection on S, contraction of the other identity rows
just keeps matrix rows S. At an undamaged v the remaining columns
of v span the entire coordinate space on S ∩ D(v), with zeros
elsewhere. This includes the identity labels at v and every column
at either child c, since D(c) ⊆ D(v). These labels come later and
cannot win. Greedy spans each prefix even if some of its columns
lost.

Consequently only the q root columns are free of this obstruction.
Each damaged node can pay for at most q identity labels at itself
and 2q outside labels at its children. This covers the union across
**all** choices of S at once. Thus

    |U(H)| ≤ q + 3q · (# damaged nodes) ≤ q + 12 |H|.

The same bound holds if one takes the union of reports from
different suspensions and charges their union. Indeed every report
is covered by the root and nodes damaged under the union of the
suspensions, even if later suspended itself. One need not assume
monotonicity of individual reports.

## Existence of the matrices

Over the rationals put distinct indeterminates in the upper triangle
on comparable pairs, reflecting to the lower triangle. The determinant
has its diagonal monomial. Every square minor between rows in D(v)
and columns at v is a nonzero polynomial as well. To see this,
specialise comparable entries to 1/(sᵢ+sⱼ) for distinct positive
integers sᵢ. On the rectangle there are no prescribed zeros.
A nonzero combination of k such columns as rational functions of
the row parameter has numerator of degree below k and cannot vanish
on k distinct rows. It is nonzero by the distinct simple poles.
Thus the product of all required determinants is a nonzero
polynomial and admits a rational nonzero evaluation. At least t
columns remain at any undamaged node.

Over the binary field fill the upper triangle on comparable pairs
with independent fair bits and reflect. For a fixed node and any
fixed nonempty subset of at most t rows of D(v), their sum on its
q columns is uniform on q bits. If a row outside the node occurs,
its q entries are independent of the others on this rectangle.
Otherwise choose one participating row at the node. Varying its
off-diagonal bits within the node sets all output bits other than
its own, then its diagonal bit sets the last one.

The probability of weight below 3q/8 is at most exp(−q/32) by
the fair-coin tail bound. With N = n/2, there are at most
N(N+1)^t tests. For L = h+1+⌈log₂ t⌉ ≥ 2 we have
log₂(N+1) ≤ 8 + L + log₂ L ≤ 5.5L.
Thus the log of the test count in natural units is at most
11tL ln 2 < 8tL = q/32. A simultaneous good choice exists.

Finally one can change only diagonal bits to make A invertible.
As a multilinear polynomial in the diagonal the determinant has
the full product with coefficient one, so it cannot vanish on the
whole Boolean cube (or use induction on principal submatrices).
Each tested sum changes in at most t places. Its weight is still
at least q/4, hence the required local condition survives.

## Scope

The obstruction allows arbitrary adaptive choices of small row
sets and a common suspension bill. It leaves open changing the
basis, processing a large projection cheaply, charging less for
restoration, and reusing internal comparisons. These distinctions
matter because the example itself is easy to optimise.
[Lean](../../LinearMatroid/SecondChoice.lean) checks the per-node
charge only. The matrix construction and spanning argument are
written proofs.
