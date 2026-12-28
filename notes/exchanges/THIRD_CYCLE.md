# Six arcs can obstruct every placement

The [two-copy test](THIRD_SPLIT.md) can fail even before we impose
a single constraint from the Hall rectangle. A six-cycle suffices.
With two exceptions and a linear rank budget needed to remove the
obstruction, there can still be a perfect matching of common exchanges.

## A rank-six example

Let X be the unit basis and Y the columns of F below. Indices start
at zero. The second matrix is the inverse over the rationals. Reducing
both modulo two also works.

    F                  F⁻¹
    0 0 0 1 1 1        0 0 −1  0  1  1
    0 0 0 0 1 1       −1 1  0  0  0  1
    0 1 1 1 0 0        0 0  1  0  0 −1
    1 0 1 0 0 1        1 −1 0  0  0  0
    1 0 1 0 0 0        0 1  0 −1  1  0
    0 1 0 1 0 0        0 0  0  1 −1  0

    P   x0 x1 y4 x2 x3 y5 x4 y0 y2 x5 y1 y3
    Q   y0 y1 y2 x2 x5 y3 x0 y4 x1 y5 x3 x4

Each nonzero F[i,j] gives an exchange xᵢ → yⱼ pointing forward in P.
Each nonzero inverse entry [j,i] gives yⱼ → xᵢ pointing forward
in Q. Thus the optima are X and Y respectively.

For rows take the reversed exchange components at X, and similarly
for columns at Y. The following coarsenings suffice. In each line
the first six colours are for X and the last six for Y.

    rows       0 1 2 2 2 2    2 2 2 0 1 2
    columns    0 0 1 1 1 0    1 0 1 0 0 1

Every reversing exchange has equal colours in its own partition.
Already rules 1 and 2 force

    q(y3) < q(x0) < p(y4) < p(x3) < p(y0) < p(x5) < q(y3).

The first and fourth steps are native. The other steps use
different colours and therefore different actual components.
Refining the partitions cannot help.

Six is shortest for these two rules with the reversed components.
A cycle must use both an A arc reversing in Q and a B arc reversing
in P, since otherwise Q or P orders its projection. The former
requires two p copies and the latter two q copies, so they cannot
be consecutive. Arcs alternate between the two shores. Going
from either marked arc to the other therefore takes at least
three steps in each direction.

Yet pairing x₀ through x₅ with Y indices 3,4,2,5,0,1 respectively
uses exchanges at both bases. Each reverses, so the desired matching
is perfect even without taking walks.

## Two exceptions and a linear cost to split

For even m ≥ 2 replace every label by a group of m. Use the
rational matrix T[i,j] = 1/(1+i+j), with zero-based indices.
Every square submatrix is nonsingular. Indeed a linear combination
of s selected columns vanishing at s row arguments gives, on clearing
the s denominators, a polynomial of degree below s with s roots.
Evaluating at the poles then forces all coefficients to vanish.
The same property holds for the inverse by complementary minors
(or by solving for a vector supported on complementary coordinates).

Put A = F ⊗ T, with X rows and Y columns. Set

    B = A⁻¹ + u v,

where u is the indicator column of the first half U of group y0,
and v is the indicator row of group x3. This changes just one
previously zero block. The new arcs y0 → x3 respect Q and have
equal column colours. Thus the same coarsenings and cycle apply.

To realise both graphs in one matroid give Y one extra column
and X one extra unit coordinate. Use

    [ A     A u       ]
    [ v A   1 + v A u ]

for Y in X coordinates. The Schur complement of A is 1 and the
top left block of the inverse is B. Expand each original order
group by group. Put the extra X first and extra Y last in P,
and the other way round in Q. This preserves all required exchange
directions. Remove just these two extra labels from the graphs.

**Every rank split tree of total price p < m/2 has a leaf with
all of the following properties.**

* At least m−p labels survive in each group.
* The two local matroids are different.
* At least m−p vertex-disjoint mandatory six-cycles remain.

Here the test keeps the original partitions or refines them.
The leaf also has common-order disagreement at most 2+2p by the
[rank budget](RANK_SPLIT.md), despite containing at least 12(m−p)
labels. Thus allowing identical local matroids as a separate
stopping rule does not repair this approach.

**Proof.** Local fundamental matrices are submatrices. The following
directed cycle uses only unchanged dense blocks of A and B.

    x0 → y3 → x1 → y4 → x3 → y5 → x4 → y0 → x2 → y2 → x5 → y1 → x0

Reverse it to measure the [cut price](SLOT_BARRIER.md#why-every-cheap-tree-retains-the-obstruction).
For each reversed arc i → j the price of a split is at least
min(left count of i, right count of j). This is the rank of that
submatrix, with the first child called left. If the split costs c
and all groups have more than 2c labels, any left count above c
forces the next right count to be at most c and hence the next
left count to exceed c. Follow the child losing at most c of
each group. After spending a total q every group still has at
least m−q > 2(p−q) members, so this continues to a leaf.
Every choice of one survivor in each of the six relevant groups
gives the same mandatory cycle.

To distinguish the local matroids take a surviving x3 label. Its
support at the local Y basis consists of surviving y4, y5 and U.
In the local X representation project onto the surviving x4
coordinates. The x3 label and all y4 and y5 labels project to zero.
The surviving U projections are independent since there are at
most m/2 of them and more than m/2 surviving x4 coordinates.
Thus any expression for x3 using that support in the X representation
would still work after deleting U. In the Y representation every
surviving U coordinate is essential and at least one survives.
This proves the difference.

The perfect matching of the small example lifts by arbitrary
bijections in the paired groups. The example is a limitation of
a particular test for matching. It gives no comparison lower bound.

## Which cycles actually matter for a Hall obstruction?

There is a separate sufficient test with no placement requirements.
On the reduced matroid M of rank d with complementary bases G,H,
take any target-free rectangle D ⊆ G, S ⊆ H of surviving labels.
Put W = D ∪ S. Use just the ordinary directed exchanges at G and H
induced on W, with no copies. Let K ⊆ W hit every directed cycle
of this induced graph. Then

    |D| + |S| − d ≤ min(rank_M(K), rank_{M*}(K)).

Indeed start with the complement of W together with K. Scan W minus K
in topological order. Each label is spanned by its incoming neighbours
in the original graph, by its fundamental circuit at the opposite
basis. They are all present. Thus the starting set spans and

    d ≤ 2d − |W| + rank_M(K).

Duality reverses both graphs and preserves acyclicity, proving
the second bound. In particular every acyclic induced set is
independent and coindependent. One can use the smaller marginal
rank over the exterior in either calculation.

For the usual inversion target every cycle in W has length at least
four, since a two-cycle would itself be acceptable. Each cycle also
uses a reversing edge of each kind. The six-cycle above is irrelevant
to this test because it contains both endpoints of a shared exchange
x0,y3. They can never both be targets. This is one reason to search
for placements tailored to the obstruction instead of paying for
all mandatory cycles.

## Verification

[Lean](../../LinearMatroid/ThirdCycle.lean) checks the binary inverse,
the order and colour inequalities, the contradictory chain, the
shared permutation, the projection pattern, the dense tour and its
rank-split propagation. It also verifies the topological rank sweep
given the spans. The matrix realisation and application of the rank
bounds are written arguments. Run
[the rational checker](../../experiments/third_cycle.py) with
`python3 -B experiments/third_cycle.py` for the base case and
m = 2,4,6. It uses exact fractions.
