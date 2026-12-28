# How many edges do two cutoffs need?

The [exchange window](ARRIVAL_SCORES.md#a-path-with-two-cutoffs) uses the fundamental
graph of **any** reference basis. Order the rows from expensive to
cheap and the columns from cheap to expensive. A window takes a
prefix on each shore. Every true greedy exchange b → x has its
endpoints connected in the window with row weights at least w(b)
and column weights at most w(x).

Can one forest, or even a constant number of forests, retain all
these connectivity tests simultaneously?

**Theorem.** For a fixed graph F and fixed shore orders there is a
unique smallest subgraph H preserving all component partitions in
all prefix rectangles. If the components of F have sizes s₁,…,sₖ,

    4^|E(H)| ≤ ∏ᵢ sᵢ^sᵢ,
    |E(H)| ≤ ½ Σᵢ sᵢ log₂ sᵢ ≤ ½ n log₂ n.

The leading constant is sharp even for fundamental graphs of binary
matroids. Thus an exact representation by a union of subforests can
require logarithmically many forests. This counts retained edges.
Finding the shore orders by sorting would itself take up to
O(n log n) comparisons.

## The rule

Index both shores starting at zero. The home rectangle of an edge
(i,j) consists of rows through i and columns through j. Keep the edge
exactly when it is a bridge in its home rectangle.

Every preserver must keep such an edge. Conversely take any cut in
any rectangle that crosses an original edge. Among the crossing edges
choose one minimising i+j. Every other edge in its home rectangle has
strictly smaller sum, so none of them crosses the cut. The chosen
edge is a bridge there. Thus the retained graph respects exactly the
same cuts. Equivalently, one can scan in increasing i+j, testing for
an existing path using only retained edges inside the home rectangle.

## Why the factor is one half

Give every vertex a counter initially one. Process the retained edges
in increasing i+j, breaking ties arbitrarily. At each edge replace
**both** endpoint counters a,b by a+b. The product of all counters
grows by a factor of at least four since (a+b)² ≥ 4ab.

Why can the counters never get too big? Immediately after a step,
each updated counter is at most the size of its component in the
current home rectangle. Indeed, the last step touching the same row
had a strictly smaller column, and conversely for the same column.
So each previous home rectangle fits inside the current one with
the current edge removed. An untouched endpoint contributes just
one. The two components before adding the edge are disjoint by the
bridge condition, so we may add their sizes. This proves the invariant
by induction. At the end each counter is bounded by the size of its
component in F, giving the theorem.

## A family that needs almost every bit of the bound

Take m = 2^h rows and m columns. Put edges on the diagonals

    i+j = m−2^k,    0 ≤ k ≤ h.

For an edge on diagonal k, colour row a by a and column b by m−b,
both modulo 2^(k+1). Its endpoints have different colours. Every
other edge in its home rectangle has smaller index sum, hence comes
from a strictly larger exponent and joins equal colours. No detour
is possible.

The number of edges is

    Σₖ (m−2^k+1) = m(h−1)+h+2 = ½ n log₂ n − n + h + 2.

This is a genuine exchange example. Over the binary field take the
matrix [I | A] with A the adjacency matrix between the shores. Replacing
identity column i by outside column j preserves a basis exactly when
Aᵢⱼ is one. Make every identity label cheaper than every outside label,
with the prescribed orders within the shores. The identity basis is
optimal and every indispensable rectangle is queried by a true exchange.

In fact those same inputs are easy to optimise given the promise of
separation. Even without the promise, two extrema and one comparison
certify separation on these inputs. This explains why a lower bound
on edges alone cannot rule out linear comparisons. In particular, an
algorithm can use one-sided tests, change the reference basis, or
certify membership without storing paths.

## A failed encoding shortcut

For the [single forest](../entropy/CONTACT_FOREST.md), degrees and a fixed
tie-break suffice to reconstruct the forest given the graph.
For these two-cutoff subgraphs even the complete vector of labelled
degrees is ambiguous. Use this fixed adjacency matrix with # for one.

    ###...
    ..####
    ..###.
    #.###.
    .####.
    .###.#

In prefix orders (215043,405231) and (230514,054231), the row degrees
of H are (2,2,3,2,1,2) and the column degrees are (2,1,2,1,4,2) in
both cases, listed by label. The first H alone contains (0,2),(5,1)
and the second alone contains (0,1),(5,2). Disjoint copies give
2^t alternatives on 12t vertices even after fixing all degrees.
This still leaves open a linear-bit description by other means.

## Checks

[WindowGraph.lean](../../LinearMatroid/WindowGraph.lean) proves cut
sufficiency and necessity, the product inequality for any list of
distinct indispensable edges ordered by index sum, and indispensability
of every dyadic edge. Its product is over vertices, with each factor
the number of listed vertices connected to that vertex. The logarithmic
form, enumeration of diagonals and binary realisation above are written
arguments. The [exhaustive check](../../scripts/check_window_graph.py) compares all
19,683 graph/subgraph pairs on three rows and three columns, tests the
dyadic examples through h = 6, and reproduces the degree collision.
