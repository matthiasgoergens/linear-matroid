# Robust inversion matching by promoting batches

Take **any two orders** P,Q with greedy minimum bases G,H. Delete k
vertices Z from each of the [two reversed exchange graphs](DOT_CELLS.md),
using the union if the deletions differ. Call their surviving components
rows (at G) and columns (at H). Can we pair almost all disagreements by
inversions inside row-column intersections?

**Theorem.** Put d = |G−H|. Restrict Q to the symmetric difference
and let L count runs of H members. There are at least

    d − 3kL

disjoint pairs b ∈ G−H, y ∈ H−G outside Z, in the same row and the
same column, with b before y in P and y before b in Q. The same holds
interchanging the orders. In fact one can use a smaller dependency
height below. No representability or base orderability is required.

This recovers the [one-run bound](ROBUST_CELLS.md) by a different
argument. With no exceptions it recovers the matching consequence of
[the dot theorem](DOT_CELLS.md). Unlike the canonical matching it can
adapt to the deletions. The loss still depends on L, which can be d.

## Two predictions for a moving order

Contract common winners and delete common losers. This preserves both
answers on the remaining labels and induces the fundamental graphs.
Keep the old row and column names on surviving labels. Write G,H again
for the two now complementary bases of size d. Drop irrelevant exceptions,
so |Z| ≤ k. The empty case is immediate.

We will vary the order T. Require only that the following comparisons
stay fixed outside Z:

* G exchanges b → y across rows must have b before y.
* H exchanges y → b across columns must have y before b.

Both P and Q respect these constraints, since a crossing cannot reverse.
Construct two predictions on the surviving labels.

1. Fix Z according to G, contracting G ∩ Z and deleting H ∩ Z. Solve
   separately in each row by contracting all remaining G labels outside
   it and restricting to the row.
2. Do the same with H and the columns.

By [improving cuts](IMPROVING_CUTS.md) each prediction is the exact
greedy answer after its own fixing. In particular a predicted bit
depends only on the predecessors of its label in its own part.

Write W for the true optimum at T. Outside Z the first prediction has
at most |(G−W) ∩ Z| false negatives and |(W−G) ∩ Z| false positives.
Indeed deleting H ∩ Z preserves every surviving winner. Then forcing
G ∩ Z to the front can displace at most as many winners as there were
missing forced elements. For false positives note that contraction
creates no new free winners, and deletion creates at most one for each
deleted winner. The second prediction has the corresponding bounds
with H. Since G,H are complementary, the two predictions disagree on
**at most k labels in total**, for every allowed T.

## Sweep the Q order

Maintain a prefix in Q order followed by the remainder in P order.
Passing a G label b into the prefix costs no change of basis. It is
already spanned by the earlier H labels of its fundamental circuit
at H. During a run of H labels we may put **any subset** of the run
next, in Q order, leaving all other labels in P order after it. These
orders are allowed. A required G predecessor of a promoted H label is
already in the prefix, and a required H predecessor of a prefix G label
was already there too.

At any such stage the promoted H labels all win by independence and
the redundancy of prefix G labels. Unpromoted H labels remain losers,
since every unpromoted label retains all its original P predecessors.
Consequently promoting s more H labels displaces exactly s G labels,
permanently. The particular displaced set can depend on the subset.

## The matching test

Take any X ⊆ G−Z and Y ⊆ H−Z with no allowed pair between them.
Within each run promote the members of Y first, then the rest.
We count the losses from X during the first of those two steps.

For this run let A be its Y members. Among the X labels displaced
by promoting A, call b good if the row prediction is correct at
both endpoints of this step. Thus it goes from winner to loser.
All others cost at most

    number of G exceptions already lost before the step
    + number of H exceptions promoted through the step.

These are the false negative and false positive bounds above. No
exception belongs to A. Thus the cost is zero in the first run
and at most k in each subsequent run.

Flip independent fair coins for the rows and promote just the red
part of A, from the same starting prefix. For each good b:

* Its row prediction is now loser if its row is red, winner otherwise.
  Indeed its row sees exactly the corresponding predecessor set.
* Its column prediction is independent of its row coin. Any y in A
  sharing both parts with b was already before b in P. Otherwise
  b,y are an allowed pair, since b cannot be in the prefix and hence
  is after this run in Q. Moving such a y forward does not change
  whether it precedes b.

So each good label contributes exactly half a disagreement in
expectation. Every outcome has at most k disagreements. Thus at
most 2k good labels are displaced in this step. This argument
requires no independence among different labels' errors.

All |Y| promotions together displace distinct G labels, at most
d−|X| outside X and at most 2kL + k(L−1) inside. Hence

    |X| + |Y| ≤ d + (3L−1)k.

By bipartite matching duality subtract this bound on the maximum
independent set from the surviving vertex count 2d−|Z|. This gives
the asserted matching.

[Lean](LinearMatroid/BatchCells.lean) checks the coin argument from
the two local predecessor tests, including the exact bound of 2k on
the good labels (`bound`), and the final arithmetic (`hall`). The
matroid reductions, batch schedule and matching duality are written
arguments.

## Batching labels far apart in Q

A run boundary matters only when a G label has to move first.
For each y in H mark as prerequisites those b in G−Z earlier than
y in Q for which y is outside Z and either

* b → y is a G exchange crossing rows, or
* b,y share both parts and b precedes y in P.

For each prerequisite b draw arcs into y from **all** members of
the fundamental support of b at H. These arcs go strictly forward
in Q. Give each H label level one plus the largest level of an
incoming neighbour, using zero for the empty maximum. The largest
level is at most the number of H runs, since each arc passes a G
label in Q.

Use the levels as batches. Just before each batch append to the
prefix all as yet unprocessed G labels whose entire H support is
already in the prefix. Each is redundant. As before, append any
chosen subset of this batch, leaving the remaining suffix in P
order. Every crossing G constraint into that subset is respected
by the first prerequisite rule. Crossing H constraints into a
promoted G label hold by the support test. All other constraints
are automatic. The observations about winners and losses are
unchanged. In the coin argument a displaced b cannot precede y
in both P and Q inside an intersection, by the second prerequisite
rule. Thus the same proof uses the number of levels in place of L.

For instance, on independent pairs bᵢ,yᵢ take P in successive pairs
bᵢ,yᵢ and Q in successive pairs yᵢ,bᵢ. There are d runs and only
one level. Conversely, take the same P and Q, but represent bᵢ by
the i-th unit vector and yᵢ by the sum of the first i unit vectors.
Both greedy answers persist. At G the reversed exchanges are just
the diagonal pairs. With no deletions bᵢ is a prerequisite of yᵢ₊₁,
and yᵢ belongs to its H support. There are d levels. The pairing is
easy here, so large height alone is no lower bound.
