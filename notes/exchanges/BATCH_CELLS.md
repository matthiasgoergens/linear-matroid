# Robust inversion matching by promoting batches

[Local promotion tests](LOCAL_BATCHES.md) run on independently chosen
subsequences, sharing one rank charge across compatible events.

[Splitting at a rank cost](RANK_SPLIT.md) extends the strong component
argument to recursive cuts. A complete bipartite set of backward
exchanges can cost one unit, independent of its vertex cover.

[Strong components after deletion](SEED_COMPONENTS.md) share a rank
budget of k after k exceptions. Matching loss is linear for bounded
component size and for simple directed cycles of arbitrary length.

[Making the last competitor lose](LATE_SUPPORT.md) bounds every masked
test on arbitrary exchange graphs. When one reversed graph is a
matching, bounded average late competition gives linear matching loss.

[Broken dots form decreasing subsequences](DOT_LAYERS.md).
Removing Z can disconnect at most λ(Z) pairs from any increasing
sequence of canonical dots across both graphs combined. Lean checks
the rank and connectivity argument.

[Charging broken pairs to ranks](PAIR_BUDGET.md) bounds the loss
after k deletions by O(k log(1+k)) for arbitrary orders when one
surviving reversed graph has maximum degree one. The bound is
independent of the promotion height.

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

[Lean](../../LinearMatroid/BatchCells.lean) checks the coin argument from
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

## Charge only the component containing an exception

There is a useful preprocessing step before measuring height. Work on
the complementary bases, **before removing Z**. Combine both full
exchange graphs, directing each arc from a member of the corresponding
basis to an outsider. Take strongly connected components D in a
topological order. These are different from the rows and columns.

Each prefix U of components is tight for both bases:

    r(U) = |G ∩ U| = |H ∩ U|.

Indeed every support of a label in U stays in U. Conversely a set
tight for both bases is predecessor closed, since a spanning subset
of a basis must contain the fundamental support. Thus these components
are the finest possible blocks in such a chain. The Lean lemmas
`tight` and `closed` verify both directions from the rank axioms.

For each D contract the preceding prefix and restrict to D. Both
restricted bases survive and the local fundamental graphs are exactly
induced. To see this at G, contract its prefix members, delete the
now-loop prefix outsiders and keep the G basis on D. No later G
element occurs in the support of a D outsider, so dropping later
elements does not affect its remaining support. The argument at H
is identical. All local exchanges therefore retain their weight
directions, certifying both greedy answers even when P,Q interleave
the components.

Apply the theorem separately, using the better direction locally.
If d_D is the local rank, k_D the local exceptional count and L_D
the local height, the total number of missed pairs is at most

    Σ_D min(d_D, 3 k_D L_D).

The local surviving components refine the original surviving ones.
In particular, pieces with no exceptions cost nothing at arbitrary
height. In the triangular example above every diagonal pair is one
strong component, so the long dependency chain disappears entirely.

### A long chain inside a single strong component

For m ≥ 4 add a hub coordinate 0. Over the binary field use the unit
basis b₀,...,bₘ and the columns

    y₀ = b₁ + ... + bₘ,      yᵢ = b₀ + b₁ + ... + bᵢ  (1 ≤ i ≤ m).

The inverse equations are

    b₀ = y₀ + yₘ,    b₁ = y₀ + y₁ + yₘ,    bᵢ = yᵢ₋₁ + yᵢ  (2 ≤ i ≤ m).

Take P to be b₀, then the successive pairs bᵢ,yᵢ for i from 1 to m,
then y₀. Take Q to be y₀,y₁, then yᵢ,bᵢ for i from 2 to m,
then b₁,b₀. The formulas certify both greedy bases. All vertices
are strongly connected: every positive b reaches y₀, which reaches
b₀, which reaches all positive y, and each positive y reaches its b.

Delete b₀,y₀,b₁. Both surviving reversed graphs consist of isolated
diagonal pairs for i ≥ 2 and the singleton y₁. Yet for 2 ≤ i < m
the arc bᵢ → yᵢ₊₁ crosses rows and is common in order, forcing the
dependency yᵢ → yᵢ₊₁. In the opposite direction the H exchange
yᵢ → bᵢ₊₁ forces bᵢ → bᵢ₊₁ by the same rule. Both heights are at
least m−1. The true matching misses exactly two pairs. Consequently
even localisation and choosing the better direction leave a genuine
gap in this estimate.
