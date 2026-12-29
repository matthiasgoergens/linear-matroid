# Robust matching when one order puts its basis first

[Promoting batches](BATCH_CELLS.md) gives a robust matching for
two arbitrary orders with loss at most 3kL after k deletions.
L is a dependency height bounded by the number of winner runs on
the disagreement set. Lean checks the coin argument.

The [two hubs](DOT_CELLS.md#two-hubs-can-spoil-every-canonical-pair)
break the canonical matching after removing just two vertices.
Here is a way to choose a different matching after seeing the damage.
It works on arbitrary matroids under a condition on **one** order.

Let G,H be greedy minimum bases for P,Q. Suppose Q puts H−G before
G−H, with no restriction on P. Delete a set Z of k vertices from
both reversed exchange graphs F(P,Q), F(Q,P). Take their component
partitions separately. Then at least

    |G−H| − 3k

disjoint inversion pairs survive **inside intersections of the two
partitions**. In particular the pairs avoid Z. They need not themselves
be exchanges. Different deletion sets can be replaced by their union.

Equivalently, starting with any reference basis H and actual optimum G,
we can respect both the **improving** components at H and the **full**
fundamental components at G after a few deletions. This is stronger
than bounding the imbalance on individual components. A pair must
stay in the same component in both graphs, and the new winner must
actually beat the old one.

## Reduce to disjoint bases

Contract common winners and delete common losers, preserving both
optima. The remaining fundamental graphs are induced subgraphs, so
connections proved here lift. Write r for the new rank, G,H for the
remaining complementary bases, and Z for the surviving exceptions,
still of size at most k. Put g = |G ∩ Z| and h = |H ∩ Z|.

Call the components of the full G graph minus Z **rows**, and those
of the improving H graph minus Z **columns**. The G graph really is
full because every exchange takes a G member to an H member, earlier
in Q. An inversion now just means b in G beats x in H under P.

Take X ⊆ G−Z and Y ⊆ H−Z with **no** such pair in any intersection.
Within each row-column intersection all Y precede all X under P.
We will show

    |X| + |Y| ≤ r + 2(g+h).

This gives the theorem by bipartite matching duality. The largest
independent set in the graph of allowed pairs on the 2r−g−h surviving
labels has this bound, so the minimum vertex cover has size at least
r−3(g+h).

## The test

For T ⊆ X, S ⊆ Y, contract H−S and keep only S and T.
Let d(T,S) count winning T labels under P. This is also the number of
losing S labels, since S is a basis of the minor. Two observations:

* d(X,Y) ≥ |X|+|Y|−r. Restricting to X ∪ H preserves all X winners.
  Contracting H−Y can cost at most r−|Y| of them.
* The count adds over columns. In the minor the fundamental graph at
  S is induced, so there is no improving edge across columns.
  [Improving cuts](IMPROVING_CUTS.md) split the greedy answer exactly.
  Within a column C this contracts all of H except S ∩ C and retains
  just the candidates T ∩ C. In particular these are fixed local
  problems with variable masks.

Give each **row** a fresh fair coin, red or blue, independently.
Keep the red part of X and release the blue part of Y. Claim

    E d(X_red, Y_blue) ≥ d(X,Y)/4.                         (1)

First release the blue part, still retaining **all** of X. Every
losing Y label still released remains a loser because extra contractions
can only enlarge its greedy predecessor set. Thus at least half the
losses survive in expectation. Winners from X pay for exactly these
losses.

Now consider one b in X. Before restricting X, its win indicator in
its column uses only the colours of **later** Y labels in the column.
Earlier Y labels are present either as contracted labels or as
predecessors. Every Y in b's own intersection is earlier than b. Thus
flipping the coin of b's row cannot affect this indicator. In expectation
exactly half these winners are red. Each stays a winner when we delete
the blue part of X. This proves (1) without any independence assumption
between different greedy tests.

[Lean](../../LinearMatroid/RobustCells.lean) checks the shared-coin estimate
inside one column, theorem `quarter`. Use the minor contracting H outside
the column's Y and retaining just that column's X and Y. The basis
hypothesis says that contraction leaves rank equal to the number of
released insiders. The proof sums over all coin strings. It also checks
the final arithmetic in `deficiency`. The column decomposition, rank
upper bound and application of matching duality are written arguments.

## Why the test cannot score highly

Write R_G, R_H for all nonexceptional red G,H labels, respectively.
The contracted set H−Y_blue contains R_H and H ∩ Z. The winning red
candidates are independent even over this latter smaller set, so

    d(X_red,Y_blue) + |R_H| + h ≤ rank(R_G ∪ R_H ∪ (H ∩ Z))
                               ≤ |R_G| + g + h.

Indeed every red H label is spanned by the red G labels and G ∩ Z,
by the definition of a row. Average to get

    E d(X_red,Y_blue) ≤ (r−g)/2 + g − (r−h)/2 = (g+h)/2.

Combine with (1) and the lower bound for d(X,Y).

## A version for arbitrary rows

Keep the columns and the exceptional set. Replace the rows by any
partition of the surviving labels. Let N be the minor fixing Z according
to H and let R be a random union of rows, with independent fair coins.
Write λ(R) = r_N(R)+r_N(complement R)−r_N(ground).

In the test we always have

    d(X_red,Y_blue) ≤ r_N(R) − |R_H|,

by independence over contracted red insiders. The expectation on the
right is E λ(R)/2 by colour symmetry. Thus the matching loses at most

    g + h + 2 E λ(R)

pairs. This allows dense fundamental graphs. For the original rows
the preceding span argument implies E λ(R) ≤ g+h.

There is also a useful interpretation without any assumption on Q.
Choose H to be any reference basis, take columns from the improving
graph at H and rows from any low-connectivity partition of N. The
bound gives pairs inside the intersections that improve in P, with
no claim about their direction under a second order. No row needs
to be a component of an exchange graph.

## What is left

This argument also works with an arbitrary partition on either side
when its crossing edges of the indicated kind are covered by Z.
The matching can be computed by ordinary bipartite matching if both
orders are supplied. This is an analysis of possible worlds, not a
claim that a comparison algorithm has learnt those orders.

For two arbitrary orders there are two obstacles. A nonreversing
G exchange can leave the row, invalidating the span bound. And an
intersection without inversions may interleave X and Y, so the two
coin lists can overlap. Replacing Q by an order putting H first
can enlarge its opposite graph and can introduce spurious inversions.
Indeed [crossing rectangles](CROSSING_PAIRS.md) show the linear
bound fails for two arbitrary orders.
