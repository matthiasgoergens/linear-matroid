# Two perfect matchings with no common edge

How badly can [robust disagreement matching](DOT_CELLS.md) fail
after removing k labels? Even if each surviving graph is a perfect
matching, we can lose arbitrarily close to **5k/2** pairs. This is
sharp for a recursive family of binary examples. The obstruction
survives allowing paths of any length, since every surviving component
has size two.

The general question is whether the loss is O(k). Here is a smaller
problem whose negative solution would refute that conjecture. Must a
binary matrix supported by the rectangle rule below have rank at
least a constant times its dimension? A proof would handle only
this template. Neither outcome directly bounds the comparisons needed
to find an optimal basis.

## The rectangle rule

Use n rectangles, all endpoint positions distinct on each axis.
Write the horizontal and vertical intervals of rectangle i as

    [P(xᵢ), P(yᵢ)] × [Q(yᵢ), Q(xᵢ)].

Think of P,Q as orders, cheapest first. A binary matrix M has ones on
the diagonal. An off-diagonal one in row i, column j needs permission
from at least one of these rules.

* F requires Q(xᵢ) < Q(yⱼ) and P(xᵢ) < P(yⱼ).
* D requires P(yᵢ) < P(xⱼ) and Q(yᵢ) < Q(xⱼ).

In words, i is strictly below j without being strictly to its right,
or strictly to its left without being strictly above it. Pick one
permission per one, writing M = I + F + D. Put r = rank M over GF(2).

**Claim.** There are two disjoint greedy bases of size d = 2n+r on
a binary matroid. Remove k = 2r labels from both reversed exchange
graphs. Each remaining graph is a perfect matching and they disagree
everywhere. The loss divided by k is therefore n/r + 1/2.

## Turning rank into exceptional labels

Double each label consecutively in both orders. Denote the two by
copies 0 and 1. Use J for the all-ones two by two matrix and S for
the swap. Prescribe the ordinary parts of two fundamental matrices

    A = I₂ₙ + F ⊗ J        (rows X, columns Y)
    B = Iₙ ⊗ S + D ⊗ J     (rows Y, columns X).

The point of doubling is that adding the same bit to both copies
preserves their parity. Indeed J² = 0, so A⁻¹ = A. Since I₂ + S = J,

    A⁻¹ + B = M ⊗ J = G H

for a rank factorisation through r coordinates. Doubling equal rows
and columns preserves rank.

Add r exceptional labels on each shore. Use the enlarged Y basis as
unit vectors, and for the enlarged X basis take the columns of

    [ B  G ]
    [ H  I ].

The Schur complement B + GH is A⁻¹. Thus the matrix is invertible
and the ordinary block of its inverse is A. This uses the fewest
possible extras per shore for the prescribed blocks. Multiplying
any such inverse by its original matrix expresses I + AB as a product
through the extra coordinates, and rank(I + AB) = r.

Place exceptional X first and exceptional Y last in P, and conversely
in Q. Each nonzero entry of the inverse represents a feasible exchange
at X. Its row wins in P by the diagonal or F rule, or by placement of
an exceptional endpoint. Likewise every row of the forward matrix
wins its exchanges at Y in Q. Thus both bases are optimal by the
fundamental circuit test.

Remove the exceptional labels. F exchanges favour X in both orders
and D exchanges favour Y in both orders. Only the diagonal blocks
reverse. These pair equal copies at X and opposite copies at Y.
No pair lies in a common component in both graphs, proving the claim.
In particular this avoids the one-sided optimality limitation of
[the interval construction](INTERVAL_FACTOR.md).

## A recursive example with exact minimum rank

Start with one rectangle and M = [1]. Given M = EV with inner
dimension r, form groups L,U,R,T of sizes n,r,n,r. L and R are old
copies. The following lists concatenate endpoint blocks. A group
letter alone means the entire corresponding old order.

    P    x_U   R   x_T   y_T   L   y_U
    Q    y_T   L   y_U   x_U   R   x_T

Within U all rectangles overlap on both axes, as do those within T.
Across groups the only permissions are the four arrows

    L → U → R → T → L.

The first two use F, the last two D. Fill them with E,V,E,V
respectively. The diagonal blocks are M,I,M,I. The resulting matrix
factors as

    diag(E,I,E,I) · ((I₄ + cyclic shift) ⊗ Iᵣ) · diag(V,I,V,I).

The outer factors have full column and row rank respectively.
The middle kernel consists of four equal vectors. Thus rank triples.

For the converse, any acyclic induced subset of the permission
digraph gives a triangular principal submatrix with diagonal ones.
Inductively take r such vertices in L together with all of U and T.
This gives 3r since omitting R breaks the cycle. Hence the rank is
minimal for these endpoint orders, even allowing other fields for
the lower bound.

At height h the rank is 3ʰ and the size is 2·3ʰ − 2ʰ, by the
recurrence n' = 2n + 2r. The matching loss is exactly

    d = (5/2 − (2/3)ʰ) k.

## A sharp bound for layouts assembled from points and bars

Here is a larger family where the same limiting constant is best.
At each node group the rectangles into children and two kinds of
terminal bundles. Use the smallest enclosing rectangle of each group.

* Children recursively obey the rule. Different children have disjoint
  projections on each axis. A child and a terminal bundle have
  disjoint projections on the bundle's assigned axis.
* A terminal bundle has an acyclic internal permission graph. For
  example all its members may overlap along one axis. Assign each
  bundle to P or Q. Bundles assigned to the same axis have pairwise
  disjoint projections on that axis.

In the example L,R are children, U is assigned to Q and T to P.
A child may lie inside the long span of a bar on the other axis.

Take acyclic subsets recursively in all children, and all bundles
of whichever direction has more vertices. Between selected groups
every arrow must go forward on that direction's axis. Hence the union
is acyclic and has at least half the vertices. This proves r ≥ n/2
and d ≤ 5k/2. The example approaches equality.

In fact these layouts admit a partition into two acyclic sets.
Recursively two-colour each child, put all P bundles in the first
colour and all Q bundles in the second. Within each colour order
the groups along the corresponding axis, using the recursive orders
inside children. Thus the half bound also holds for arbitrary
nonnegative vertex weights, by taking the heavier colour.

## Arbitrary rectangles

Let a be the maximum acyclic subset size and w the maximum number
of pairwise disjoint horizontal projections. Then w ≤ a ≤ r and

    n ≤ a (1 + floor(log₂ w))       for n > 0.

Indeed any horizontally separated groups have no backwards arrows.
Pierce all horizontal intervals with w points by repeatedly taking
the earliest remaining right endpoint and removing intervals it hits.
The triggering intervals are disjoint, proving the count. Split at a
median piercing point. Intervals containing it form an acyclic set
since only F can apply. The two remaining sides have widths at most
floor(w/2) and their acyclic capacities sum to at most a. Charge at
most a vertices per level. Either axis works.

This leaves a logarithmic gap. To beat the recursive example one
needs a layout where even the best acyclic subset has fewer than
half the vertices, and a way of realising the rank saving.

## Checks

[Lean](../../LinearMatroid/RectanglePairs.lean) verifies the local
bit identities, four group permissions, cycle kernel, loss formula,
and counting bounds given the recursive inequalities. The geometric
decompositions and matroid realisation are written proofs.
[The checker](../../experiments/rectangle_pairs.py) constructs and
inverts the full binary matrices through height five and checks every
exchange against both orders. At height five d = 1151, k = 486 and
each surviving matching has 908 edges.
