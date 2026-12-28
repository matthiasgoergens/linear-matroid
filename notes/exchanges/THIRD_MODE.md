# Three orders suffice for interval matching

[Two copies of the precedence constraints](THIRD_SPLIT.md) give
loss at most floor(9k/2) under interval separation and allow
separate placements in the leaves of a rank split.

[Switching rows](HYBRID_CELLS.md) lost a factor depending on how many
rows meet each column. A third choice per row removes that factor.
The extra order is designed for a Hall obstruction and can be different
for every obstruction.

**Theorem.** Give each label two positions p and q on a common line,
with strict orders P and Q and minimum bases G and H of the same
matroid. Write d = |G minus H|. Contract common winners and delete
common losers. Exclude k labels from the remaining ground and
partition the survivors twice, into rows and into columns. Assume

* every G exchange x → y across rows has
  max(p(x),q(x)) < min(p(y),q(y)),
* every H exchange y → x across columns has
  max(p(y),q(y)) < min(p(x),q(x)).

Here arrows go from winners to losers and only surviving endpoints
count. Then at least **d − 7k** disjoint pairs x in G minus H and y in
H minus G survive in the same row and column with

    p(x) < p(y) and q(y) < q(x).

There are no bounds on sizes, incidences, alternations or degrees.
For instance use any two completions of intervals on one certified
chain. After exceptions, take components of the exchanges with
overlapping intervals at each basis separately. This is a robust
matching through the two component partitions even if a single
exception used to connect the whole graph.

The common line is important. The [general question](DOT_CELLS.md)
allows every exchange that points forward in both orders to cross
groups. Such an exchange can reverse when we mix positions.

## What the two minors buy

Use the [two fixings](HYBRID_CELLS.md#fix-exceptions-two-ways).
They put aside t ≤ k labels per shore including all exceptions.
On the survivors X and Y of size n = d−t each we have two matroids.

* A has P basis X and Q basis Y.
* B has Q basis Y.
* On any one order at most w ≤ t winners of A lose in B. Both
  bases lie in the greedy answer of a common restriction of rank n+w.

Give each label any position between its two positions inclusive.
The separation conditions persist at X in A and Y in B because their
fundamental exchanges are induced. Thus [local greedy](IMPROVING_CUTS.md)
computes A independently in each row and B independently in each
column. Each row uses one fixed minor for all tests, obtained by
contracting exterior X and deleting exterior Y. Each column uses
the opposite convention. In particular, if a row uses p positions,
all its X labels win in A. If it uses q positions, all its Y labels
win in A. This holds whatever positions are used elsewhere.

## A third position for every label

Take D ⊆ X and S ⊆ Y with no desired pair between them. Call their
members targets. We construct positions r separately within each
cell, the intersection of a row and a column. They have two properties.

1. A D target moves no later than p and keeps after it every label
   of its cell that followed it in P.
2. An S target has the same guarantee relative to q and Q.

To see why this is possible, refine coordinates first so all 2|U|
positions are distinct, where U is the surviving ground. For a D
target x call p(x) its deadline a(x) and q(x) its other position e(x).
For S targets reverse the roles. If x,z are targets of opposite
types in a cell, then

    a(x) < e(z)  implies  e(x) < a(z).                       (1)

Otherwise the two would give a forbidden inversion. Start each
target x at the earliest of its deadline and the deadlines of all
opposite targets z in the cell with a(x) < e(z). Place targets
advanced to a deadline immediately before its owner, in increasing
order of their own deadlines. Keep an unadvanced target at its
deadline. Put every nontarget at its later position.

By (1) there is room for every advance strictly after the other
position of the advanced target. For same-type targets, earlier
deadlines have a superset of the available opposite deadlines.
Thus they keep their order, including at ties. For opposite types
with a(x) < e(z), x is placed by the deadline of z. If z stayed
there, x precedes it by the tie rule. If z advanced to the deadline
of v then (1) gives a(x) < e(z) < a(v), so x still precedes z.
Nontargets cause no difficulty since they take their later position.
This proves both properties. All r positions are in the original
intervals. Arbitrarily small shifts immediately before a deadline
can be implemented as formal slots.

## Count winners three ways

Independently give each row one of the three modes P,Q,R with equal
probability. Every member uses its p,q,r position respectively.
For x in X the native mode is P. For y in Y it is Q.

**Fix all row choices except the row of one target.** If it wins
in B in its native mode, it also wins in B in mode R. Indeed B uses
a fixed column minor. Within that column only its own cell changes
positions. Its predecessor set inside the cell can only shrink by
the construction. Outside the cell the competitors stay put while
the target moves earlier or stays put. Apply diminishing returns.

For each label score one point if it wins in B, plus two points if
it is in native mode and loses in B. On every assignment the total
is at most n + 2w. Indeed all native labels win in A, so at most w
of them can miss in B.

Summing the scores of one label over the three choices for its row
gives at least one point, and at least two for a target. A native
loss alone pays two. A native win of a target repeats in R.
Averaging and summing over the 2n labels proves

    2n + |D| + |S| ≤ 3(n + 2w).

Hence the Hall deficiency is at most 6w. Explicitly, for each D take
S to be the complement in Y of its neighbours in the desired graph.
There is a matching of size at least n−6w ≥ d−7k. All the orders
in the proof are hypothetical. The argument charges no comparisons.

## A posterior test that permits large groups

At a comparison history, let each possible order specify exceptions
and a partition satisfying the interval hypothesis with the public
brackets. Write e for the expected number of exceptions. For an
unordered pair i,j let aᵢⱼ be the posterior probability they share
a surviving group and i precedes j, and bᵢⱼ the probability they
share one and j precedes i. Two independent posterior draws satisfy

    E |G minus H| ≤ 14e + 2 Σ_{i<j} aᵢⱼ bᵢⱼ.                (2)

Use the union of their exception sets. Every matched pair must lie
in both groups and reverse. Comparable pairs contribute zero.
One can also replace the sum term by the expected maximum matching
size in the graph of shared reversing pairs, ignoring memberships.
A single prediction with at most the displayed expected error exists
by averaging. Computing it from the law is free in this model.

In particular if a comparison procedure achieves the right side
at most n/96 in expectation for every prior and every matroid in
expected O(n) comparisons with a uniform constant, minimax gives
a worst-input predictor. Apply minimax to error plus a sufficiently
small positive multiple of cost, using the [n/24 slack](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
[Prediction repair](../repair/PREDICT.md) then gives exact expected
linear comparisons. A general construction of such brackets and
partitions is still missing. The improvement here is that the
exception cost is independent of group size, even for large private
groups that meet in many small cells.

[Lean](../../LinearMatroid/ThirdMode.lean) verifies the deadline
construction on targets, including slot bounds and required strict
orders, preservation of a rank increase, and the three-way counting
argument through the numerical deficiency bound. The passage to
the two minors, their decomposition, assembly of the scores from
the local tests, Hall's theorem and the posterior consequence are
written arguments.
