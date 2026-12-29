# Short paths really can lose a logarithm

[Crossing rectangles](CROSSING_PAIRS.md) disprove linear robust
matching loss. Removing k labels can destroy Ω(k log k / log log k)
pairs even with two optimal bases and two surviving perfect matchings.

The [interval example](INTERVAL_FACTOR.md) lost a logarithm but one
of its two bases was suboptimal. Here **both bases are optimal**.
We change just one requirement in the [robust matching problem](DOT_CELLS.md).
Can the two paths certifying a pair have bounded length?

**No.** For any integers q ≥ 1, h ≥ 1 put t = 2^h, k = 2t and
m = ht/2. There is a binary matroid with complementary minimum bases
G,H for two strict orders P,Q. After deleting the same k labels from
the two reversed exchange graphs, there are n = t+(q+1)m labels on
each shore.

* At G the graph consists of n independent edges.
* At H it consists of m disjoint paths of length 2q+1 and 2t isolated
  vertices. The G edges on each path pair its two ends and match
  consecutive internal vertices.

Thus unrestricted matching recovers n−t pairs. Requiring distance
at most 2q in both graphs recovers **exactly qm**, losing an extra

    m = (k/4) log₂(k/2)

pairs. Even the best rematching cannot avoid this loss. At q=1
this separates common direct exchanges from connectivity with
components of size at most four. Taking q=h gives unbounded required
distance and still loses the same number of pairs relative to k.
There is no lower bound here against unrestricted optimisation.

Here is one component for q=2. The top line gives all the H edges.
In G the endpoints pair together and each internal x pairs with its
own y.

    y_T — x_1 — y_1 — x_2 — y_2 — x_T

The construction inserts the middle of this path to fix an illegal
exchange in the original example. It is essential that the repairs
do not increase the number of exceptional labels.

## Construct the two exchange matrices together

All arithmetic is over GF(2). An index i gives two labels x_i in G
and y_i in H. Build an invertible n by n matrix C and factors E,F
of sizes n by t and t by n. Use y rows and x columns in

    D = C + EF.

The desired ordinary blocks at G and H will be C⁻¹ and D respectively.
At height zero use C=E=F=[1], so D=[0]. Take P = x,y and Q = y,x.

For the step from height h to h+1 use two copies L,R of the old
construction and q+1 new groups of t indices each. Name the groups
U₁ through U_q and T. Primes denote the enlarged matrices. In
the order L,U₁,...,U_q,R,T, C' has diagonal blocks C,I,...,I,C,I.
Its only other blocks are

    L → R      EF
    L → U₁     E
    U_j → U_{j+1}    I         (1 ≤ j < q)
    U_q → R    F.

Take the following block rows and columns. A bracket in the table
is an indicator multiplying the identity. For q=1 both apply.

| group | E' block row | F' block column, written as a vertical pair |
| --- | --- | --- |
| L | (E,0) | (F,0) |
| R | (0,E) | (F,F) |
| U_j | (0,[j=q] I) | ([j=1] I,0) |
| T | (I,I) | (0,I) |

In P use this order, keeping the recursive orders inside L and R.

    all x_U, R, x_T, y_T, L, all y_U

In Q use

    y_T, L, U₁,...,U_q, R, x_T

where each U group lists y_i,x_i consecutively for each coordinate.
All unspecified ties use index order.

## Check G and the cancellation

Solve C'v = b. First v_R = C⁻¹ b_R. Each v_Uj is the sum of b_Uj
through b_Uq plus F v_R. Consequently

    v_L = C⁻¹ (b_L + E (b_U₁ + ... + b_Uq)).

The two copies of EF v_R cancel. This is the point of the extra
groups. An entry from x_L to y_R in the inverse could violate P.
There are none. Apart from the two old inverse blocks, all new
off-diagonal entries go from L to U, from U to R, or from an
earlier U group to a later one. Each goes forward in both orders.
All new diagonal entries are one, with x before y in P and y before
x in Q. This proves the matching assertion at G by induction.

## Check H and the distances

In D' the L,R diagonal blocks are the old D. The L to R, L to U₁
and U_q to R blocks cancel. The T diagonal cancels too. Outside
the old copies the only nonzero blocks are

    R → T      E           T → L      F
    T → U₁     I           U_q → T    I
    U_j → U_j  I           U_j → U_{j+1}  I   (j < q for the latter).

These name arrows from y to x. All respect Q. The first line
respects P as well, so it contributes no reversed edge. Every edge
of the other two lines reverses in P. Coordinate by coordinate
these are precisely the paths displayed above. No path joins
different copies or different coordinates. At each step their
count doubles and increases by t, giving h·2^(h−1) at height h.
The original singleton copies supply the isolated vertices.

## Put both blocks in one matroid

Use H as the coordinate basis. Add t exceptional x labels and t
exceptional y labels to the ordinary shores. The full columns of
G in these coordinates are

    [ D  E ]
    [ F  I ].

The Schur complement of I is C, proving invertibility and giving
C⁻¹ as the ordinary block at G. A nonzero entry of either full
coordinate matrix is exactly a feasible exchange at that basis.
Put exceptional x first and exceptional y last in P. Reverse those
placements in Q. Thus every feasible exchange out of G respects P
and every exchange out of H respects Q, including all exceptional
ones. Both are genuine greedy optima. Deleting the exceptional
vertices from the graphs leaves exactly the ordinary blocks above.

## Matching upper bounds

Now take any matroid with d disagreements per shore, k deleted
vertices and a matching on the first surviving reversed graph.
Use the [pair reduction](PAIR_BUDGET.md) to keep at least d−k
pairs, and write H for the second surviving reversed graph
restricted to those endpoints. A path here is also a surviving path
in the original problem. Put W = k(1+floor(log₂ k)) for k ≥ 1.

**Basic test.** Any subfamily of pairs with no edge of H from *any*
of its y labels to *any* of its x labels has size at most W.
Indeed in [the one-cut proof](PAIR_BUDGET.md#one-cut-inside-w)
use all such pairs through the cut. The only purpose of the colours
was to ensure this absence of edges. Thus the charge per cut is
at most the local mark count, with no factor four. The same median
recursion proves the test.

**Forests.** If H is a forest, all but at most k+4W pairs can be
matched using just common edges. On indices whose own edge is
missing, join two indices when H links their endpoints. On any s
positive indices there are at most 2s−1 such edges, since the
original forest uses at most 2s vertices. Repeatedly remove a
vertex of degree at most three and colour in reverse with four
colours. Each colour passes the basic test. This proves a sharp
order of growth Θ(k log k) for every fixed positive distance cap,
even if the forest is required to be a union of paths.

**Arbitrary second graph.** Paths of length O(log(k+1)) suffice
to lose O(k log(k+1)) pairs. More precisely, let r > 2 be an
integer. If m > 0 pairs have H distance greater than 2r, including
infinite distances, then

    m ≤ 4 W (2m)^(2/r).

Restrict H further to the endpoints of these m pairs. Distances can
only increase. Choose j uniformly from 1 through r and take a uniform
random permutation of the 2m vertices. Assign each vertex to the
first centre in the permutation within distance j. Every part has
diameter at most 2j in the graph, so matched endpoints are in
different parts.

Fix x and let b_i count vertices at distance at most i from it.
If the earliest centre in its (j+1)-ball lies in its (j−1)-ball,
then x and every neighbour receive that same centre. This happens
with conditional probability b_{j−1}/b_{j+1}. The product of these
ratios over j is b₀ b₁ / (b_r b_{r+1}) ≥ (2m)^(−2). By arithmetic
mean versus geometric mean the probability averaged over j is at
least (2m)^(−2/r).

Colour the parts independently red or blue. Keep each pair whose
x passes that neighbourhood test and is red, with y blue. Every
neighbour of each retained x is red. Thus the basic test applies,
and the expected count proves the inequality. Taking

    r = 2 + 2 ceil(log₂(8W))

gives 2m ≤ (8W)^(1+2/(r−2)) ≤ 16W. We can therefore match at
least d−k−8W pairs using paths of length at most 2r. At k=0
the uncoloured basic test has zero budget, so even a single
missing diagonal is impossible.

This extends the previous unrestricted-distance bound to logarithmic
distance without any dependence on ground set size. The construction
above with q proportional to h shows that at this distance scale the logarithmic
factor in the loss can still occur (choose q larger than the
prescribed radius if necessary).

## Checks and implications

[Lean](../../LinearMatroid/LongDetours.lean) verifies the helper equations
and cancellation in each coordinate, the cross terms of the binary
factor product, the distance lower bound for walks on a path and
both count recurrences. It also checks the uncoloured recursion,
the local neighbourhood test and the telescoping product. The
matrix assembly, order checks, matroid interpretation and probability
argument are written proofs. Run
`python3 -B experiments/long_detours.py` to build and invert the full
matrices. It checks every exchange at both bases and the exact
surviving graphs for heights 0 through 6 and q in {1,2,3,7,12}.

This distinguishes two uses of detours. [Changing basis](PIVOT_CUBE.md)
explains a missing exchange via the **full** fundamental graph.
Here we measure distance using only exchanges reversed by the
other order. In this family the long paths are vertex disjoint.
Charging their total length would still cost linear space. The
example rules out imposing a fixed radius at a cost of O(k) pairs.
