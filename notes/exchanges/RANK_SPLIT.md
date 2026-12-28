# Splitting a strong component at a rank cost

[Two copies of the precedence constraints](THIRD_SPLIT.md) give
loss at most floor(9k/2) under interval separation and allow
separate placements in the leaves of a rank split.

[Matching outside a smaller problem](EXTERIOR.md) bounds the
remaining disagreement by placing matched labels on either side
of a scan. It removes the dense attachments at zero rank cost.

[A single hole defeats cheap splitting](DENSE_SPLIT.md) gives a rational
example where every cheap tree retains a large leaf with different
minors. Dense exchanges give a separate matching rule for such leaves.

We can now cut **inside** the [strong components](SEED_COMPONENTS.md)
left after removing k exceptional labels. At each node choose either
side of a proposed split L,R to go first. If L goes first the price is

    ρ(L) = r_A(L) + r_B(L) − |L|,

using the two current minors. Pay the cheaper direction. For any
binary tree of these splits, of total price p, the sum of the worst
greedy disagreements in the leaves is at most **k + 2p**. The orders
witnessing these disagreements can be chosen independently in each
leaf. Zero price recovers the previous strong component split.

In particular, if p = O(k) and each leaf consists of either identical
local matroids or at most a constant number of labels, the loss in
robust inversion matching is O(k). The same holds if the small-leaf
condition is replaced by simple directed cycles of arbitrary size.
Both the number of crossing exchanges and their minimum vertex cover
can be unbounded at price one.

## Which minors?

As in [the previous result](SEED_COMPONENTS.md), contract common
winners and delete common losers of two orders P,Q. This leaves two
complementary bases G,H of size d. Remove k labels Z from the two
exchange graphs. On the surviving labels U put X = G ∩ U, Y = H ∩ U.
The root matroids A,B fix Z according to G,H respectively.

For **any** node V, fix all labels outside V according to G in A
and H in B. This means contracting the indicated basis members and
deleting the outsiders. We use A,B for the resulting local matroids.
Their complementary bases are X ∩ V and Y ∩ V. The fundamental graphs
are induced. The two local bases still win under the restrictions
of P,Q. In particular any matching and its two connecting walks
proved in a leaf lift to the required surviving graphs.

Write D(V) for the maximum number of labels whose memberships differ
when A and B are optimised on the **same** order of V. The
[joint seed theorem](JOINT_SEEDS.md) gives

    D(V) = |V| − 2 τ(V),

where τ is the minimum number of seeds spanning V under the two
closure rules. Here no precedence constraints are used. At the root
the two greedy answers lie in the greedy answer of the common
restriction, of size at most d. Their sizes sum to 2d−k, so
D(U) ≤ k. One can use the actual D(U) in place of k in the budget.

## Concatenating two witness orders

Take any orders of L,R. Compare each child's answer with the
corresponding portion of the parent scan in the order L then R.

* On L the parent contracts fewer labels. Every local winner
  survives. The extra winners in A number r_A(L) − |X ∩ L|,
  since the local basis on L has exactly |X ∩ L| labels. The
  analogous count for B gives a combined total of ρ(L).
* On R the parent scan sees all of L. The local scan sees only
  the contracted basis labels from L. Each parent winner is
  therefore a local winner by diminishing returns.

The parent can gain at most ρ(L) shared winners over the two local
answers combined. Take orders minimising the two local overlaps.
Then τ(V) ≤ τ(L) + τ(R) + ρ(L), or equivalently

    D(L) + D(R) ≤ D(V) + 2ρ(L).

This is a bound on separate optima, so each node can choose its
orientation independently. Summing cancels all internal D terms.
The factor two is sharp. Take two identical rank-one uniform
matroids on two labels with complementary reference bases. The
parent disagreement is zero, splitting into singletons costs one in
either direction, and each leaf has one loop versus one coloop.

The price is nonnegative. It vanishes exactly when L is closed
under taking predecessors in the union of the two full fundamental
graphs. In representation coordinates its two terms after subtracting
the basis counts are ranks of the two submatrices with basis rows in
R and outsider columns in L. This is the dimension left on projecting
the L labels modulo the span of their own basis members. It can
be much smaller than the number of nonzero entries. No representation
is required to compute the price.

## Converting disagreement to matching loss

D(V) = 0 exactly when the local matroids coincide. Indeed equality
of greedy answers on all orders implies equality of ranks on every
set by putting it first. For such a leaf use the
[dot matching](DOT_CELLS.md). For other leaves simply dropping all
labels loses at most

    (k + Σ_{leaves with D(V)>0} |V|) / 2

pairs including the exceptions. If each dropped leaf has
|V| ≤ c D(V), this is at most (k + c(k+2p))/2. A size bound c on
each dropped leaf suffices since positive D is integral. A directed
cycle of length at least four also qualifies with c = 2 since one
seed suffices. Two-cycles match directly.

This gives a recursive sufficient condition with actual rank charges.
A bound on the price of each split alone does not control the sum.
The argument does not yet guarantee a suitable tree on arbitrary input.

## One dense binary component

Take even m ≥ 4. There are 2m ordinary labels on each shore,
indexed in two halves L,R of size m per shore. Write J for an
all-ones matrix of the required dimensions. Let A₀ = I + J of size
2m over GF(2). Let B₀ equal A₀ with its bottom-left m by m block
zeroed. Give H the coordinate basis and G the following columns
with one extra label per shore.

    [ B₀   1_R ]
    [ 1_Lᵀ  1  ]

The Schur complement is A₀, its own inverse because 2m is even.
The two ordinary fundamental matrices at G,H are A₀,B₀. Put G
first in P and H first in Q. Delete the two extras from the graphs.
Each half is strongly connected since its arcs are bidirectional
off the diagonal. The A₀ arcs join the two halves in both directions.
The two ordinary matroids differ since A₀⁻¹ differs from B₀.

Putting L first costs one. All m² arcs from R to L form one complete
bipartite graph from G members to H members, with minimum vertex
cover m, while the corresponding matrix has rank one. Putting R
first costs two. In each child both diagonal blocks are I + J of
size m, again self-inverse. Both local matroids therefore coincide.
The split certifies matching all ordinary labels despite the one
large component and the different parent matroids.

[Executable checks](../../experiments/rank_split.py) verify the full binary
completion, both directed prices, strong connectivity and the child
identities for selected even m up to 64.

## Lean

[RankSplit.lean](../../LinearMatroid/RankSplit.lean) proves the scan inequality
from the two contraction inclusions and the price identity, concatenates
the witness orders through an arbitrary split tree and proves the leaf
budget from the root rank bounds. It works directly with the original
rank oracle and masks of contracted elements. The graph application
and binary example are written proofs.
