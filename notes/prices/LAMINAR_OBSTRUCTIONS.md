# Three unavoidable families for recursive packing

**Theorem.** On a minor-closed class of finite matroids the following
are equivalent.

1. The [binary packing height](BINARY_PACKING.md#2-lift-the-whole-tree-through-minors)
   is bounded.
2. The class omits some fan cycle matroid, some laminar matroid and
   the dual of some laminar matroid. The two laminar witnesses may
   be different.

Consequently, under these exclusions **exact minimum-basis
optimisation costs expected O(n) comparisons on every input**.
Apply the [height algorithm](BINARY_PACKING.md#3-from-height-to-optimisation).
No representation is needed. The constant can depend on the exclusions
and all unweighted computation is free.

Equivalently, a minor-closed class of unbounded height contains
all fans, all laminar matroids, or all duals of laminar matroids.
Each of those families itself admits linear comparisons.

Recall the height test. Start at a connected minor. Below each node
put two nonempty connected matroids whose direct sum is a minor of
that node. Count the levels in a full binary tree. One singleton
is allowed as a leaf.

## 1. Keep the branching after thinning

Suppose height is unbounded but a fixed fan is excluded. The
[simultaneous basis lift](BINARY_PACKING.md#2-lift-the-whole-tree-through-minors)
gives a fundamental graph containing a tall binary tree of connected
vertex sets with incomparable sets disjoint and anticomplete.
Induced paths have bounded length by [the fan argument](WITNESS_CLOCK.md#4-why-excluding-a-fan-suffices).
As in the [chain thinning proof](BINARY_PACKING.md#1-a-binary-tree-inside-a-graph),
choose a bounded padded path P(a,b) inside a's set for each
strict ancestor a of b. Thin on the matrix of touches between
P(a,b) and P(c,d) for a < b < c < d. The zero matrix would give
a long induced path. Hence there are fixed positions r,s such that
the vertices at those positions coincide or are adjacent on every
such chain.

This time keep **two** branches for recursion. At each desired
tree vertex u choose a < b and set xᵤ = P(a,b)[r]. On one side
below b take c < d and set yᵤ = P(c,d)[s]. Reserve a dummy y
on another branch incomparable with c, still on that side.
On the other side below b use two incomparable subtrees for
the recursive calls. This costs only a constant number of levels
per desired level. All private branches, including the dummies,
are pairwise incomparable.

We obtain arbitrarily tall complete binary trees with

    xᵤ adjacent to yᵥ    iff    u is an ancestor of v, including equality.

Indeed a descendant's y touches xᵤ by the common matrix. Every
other y lives in an incomparable set relative to a. The two
private y's of u cannot touch each other and both touch xᵤ.
Consequently xᵤ equals neither of them, and it cannot equal any
other y since those do not touch its private y. Distinct x's have
different descendant sets. All y's are adjacent to the root x, so
all x's are on one side of the bipartition. Discard the dummies.

Pass to one orientation with unbounded heights, dualising the
whole class if necessary so that x's are basis rows and y's are
nonbasis columns. Duality swaps the sides of the fundamental graph.
In either orientation induced path lengths are still uniformly
bounded in all minor fundamental graphs. We show that the chosen
orientation contains **every dual laminar matroid**.

## 2. Force full rank on chains

Project onto these trees by contracting unused basis elements and
deleting unused outsiders. For row set I and column set J of equal
size, say the square is full if replacing those rows by those
columns gives a basis. Equivalently J has full rank after contracting
the other rows. This test survives further removal of unused pairs
by contraction of the row and deletion of the column.

Fix any positive integer t. For m from 1 to t colour each chain
of 2m vertices by fullness on its first m rows and last m columns.
Successive [chain thinning](../../LinearMatroid/ChainThinning.lean)
leaves as tall a binary tree as desired with each test constant.

All these colours must indicate fullness on a sufficiently tall
thinned tree. Singletons succeed by adjacency. Otherwise let k+1 be
the first failed size and take a long branch. Along it the graph
is exactly a half-graph. The [two-block basis switch](HALF_GRAPH.md#4-the-first-failed-size-gives-a-fan-by-switching-bases)
uses only the separated tests. It groups k rows followed by k
columns repeatedly. The columns form a new basis in the projected
minor. Each old basis block lies in the closure of the current
and previous column blocks, since two column blocks project to
rank at most k on the preceding rows. Thus the new connected
fundamental graph has edges only within or between successive
blocks. Its diameter would be unbounded, a contradiction.

No test involving two incomparable branches has been homogenised.

## 3. Realise slots on any prescribed rooted tree

Put slots and applicants at the nodes of a finite rooted tree T.
An applicant may take any slot at its node or above it. Each slot
can be used once. We will realise the matroid of matchable sets
of applicants. Write t for the total number of slots and n for
the number of applicants. For t=0 use loops, obtainable by contracting
the whole basis. Otherwise use Section 2 with this t.

Assign to each node a segment of a branch of the thinned tree.
Below the segment take disjoint incomparable subtrees for its
children. A few extra levels give any required finite arity.
In a segment take first one row per local slot. Then for each local
applicant reserve its own consecutive pool of

    1 + t · 2^(t+n)

candidate columns. The required tree height is finite. Contract
every other basis row and delete unused columns. Denote the
retained basis of slots by B.

Let D be the allowed slots of one applicant, d = |D|. Every column
in its pool lies in the closure of D by its fundamental support.
For d positive **any d of them span D**. Indeed their positions
and the d row positions are separated on one chain. The square is
full, so these columns are independent even after contracting B−D.
They therefore span the rank-d flat of D before that contraction.
For d=0 every candidate is a loop.

Choose one column per applicant in any order. For every subset H
of the slots and previously chosen columns which does not span D,
avoid the closure of H. Each such closure contains at most d−1
candidates for positive d, by the preceding property. Fewer than
the pool size are forbidden in total. When d=0 there are no tests.
The chosen column z satisfies simultaneously

    z is spanned by H    iff    D is spanned by H.                 (1)

This prevents hidden dependences between branches. The zero
pattern alone need not ensure (1).

Delete B after making the choices. A matched set is independent.
Start from B and in choice order replace each assigned slot by its
applicant. The rest of the current basis cannot span the assigned
slot, so (1) makes the replacement legal. Only previously chosen
columns occur in this test. Conversely, for every subset of an
independent set its size is bounded by the number of slots in the
union of its allowed sets, by spanning. Hall's theorem gives an
assignment. This completes the minor construction.

## 4. Identify the laminar dual

Take any nonempty laminar matroid N. Add the whole ground set as
root and use the actual rank qᵥ of each quota set Aᵥ as its capacity.
This preserves the independent sets. Omit empty quota sets. Children
are maximal proper quota subsets. Place each label at its smallest
containing node. Write

    e(v) = |Aᵥ| − qᵥ,          slots at v = e(v) − ∑_{child w} e(w).

These counts are nonnegative by subadditivity of rank on the
disjoint child sets together with the private labels. Thus e(v)
slots lie in the subtree at v, and there are |E|−r(N) slots overall.

A set of this last size fills the slots exactly when at least e(v)
of its labels lie in Aᵥ for every v. Necessity follows since no
outside label can fill a subtree slot. For sufficiency fill the
children first, passing unused labels upwards. The inequalities
leave enough at each node to fill its own slots. The conditions
on the complementary set are precisely the quotas of N, with
total size r(N). Therefore the matching matroid is N*.

Combining the sections, unbounded height under fan exclusion
forces either all N* or all N in the original class, according to
which orientation occurred at unbounded height.

## 5. The converse and scope

Fans have unbounded height by splitting the alternating path in
their spoke fundamental graphs into two shorter paths with one
vertex omitted. The two induced paths give a direct-sum minor.
For laminar examples begin with a parallel pair. Take two copies,
add a new free singleton as a third summand, then truncate the
direct sum by one rank. This adds just a root quota. Deleting the
singleton recovers the direct sum of the two copies. The new
matroid is connected since every label lies in a basis of the
untruncated sum, and each such basis becomes a circuit containing
the singleton. Thus height grows by at least one. Dualising gives
the third family.

In particular one may allow every nested staircase. For example
the minor closure of direct sums of nested matroids has unbounded
staircases and unbounded direct sums of parallel pairs. Each
connected minor is nested, hence has no direct sum of two parallel
pairs as a minor. A connected child of size at least two contains
a parallel pair as a minor, so height is bounded here.

The classification concerns a structural parameter. It gives no
superlinear lower bound when the parameter grows. The general
linear-comparison question remains open.

## Verification

[AncestorPattern.lean](../../LinearMatroid/AncestorPattern.lean) proves
`extract` from the connected regions, bounded induced diameter and
symmetry of the graph. It uses [the nonzero entry](../../LinearMatroid/PackingComb.lean)
to obtain arbitrary finite heights of the pattern in Section 1.
In its recursive definition the root row meets every column,
the private column misses all descendant rows, and the child
blocks are disjoint and anticomplete. The dummy argument ensures
contacts are actual edges.

[SlotColumns.lean](../../LinearMatroid/SlotColumns.lean) verifies the
rank argument in Section 3. The theorem `projected` derives spanning
from full rank after contraction and containment in the allowed
flat. Theorems `choose` and `realise` give one representative per
pool satisfying (1) for all earlier tests. Theorems `inheritTests`
and `matchRank` show that every sublist is independent exactly when
it can be assigned distinct slots. Lean uses both directions of
(1) to prove this last equivalence directly, without Hall's theorem.
The pool hypotheses include distinctness within a pool and the
spanning property for every d-element sublist. The application
reserves disjoint pools and reads the list in reverse choice order.

The chain rank dichotomy, tree embedding, laminar dual identification
and transfer to comparisons remain written arguments. See also the
[earlier graph formalisation](BINARY_PACKING.md#what-lean-checks).
