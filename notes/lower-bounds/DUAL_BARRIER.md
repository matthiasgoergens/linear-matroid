# Alternating the two price completions

**The repeated completion lower bound survives arbitrary changes of
polarity.** In [the tree example](../prices/ROUTE_BARRIER.md), visit nodes
in preorder, left child first. At each node list its winners on
arrival, and at a leaf list its losers after its winners. Use that
order for the weights. Every exchange still points forward. The
identity columns therefore form the optimum. Equivalently we may
keep all winners before all losers with the same orders within sides,
since the two completion routines compare only within sides.

Choose any sequence of r ≤ (1−δ) log₂ h rounds for fixed 0 < δ < 1.
Each round can choose its masks and its polarity after all earlier
completions. It keeps all previous edges. A menu of linear-length
Ferrers list families covering a constant fraction of every perfect
matching still costs Ω(N log h) bits. We even allow different runs
for different matchings without charging for the runs.

This leaves the same distinction as before. A single extra guessed
order, the traversal itself, would handle this particular instance.
The obstruction concerns the inference rules, not the information
content of the true directions or the cost of matroid optimisation.

## One language for both polarities

Call winners rows and losers columns throughout. In a reverse round
transpose the graph and reverse both orders. On each active column
x let F(x) be its most expensive active neighbouring row. For an
active row y let Q(y) be the cheapest F(x) over its active neighbours.
Ignore selected isolates. Use the [two walk moves](../prices/ROUTE_BARRIER.md#the-moves-in-one-round)
on rows. From F(x) go to any active neighbour of x, and from y go
to Q(y). Write A for this reachability, including active identities.
A column x acquires a row y exactly when F(x) reaches y, in addition
to keeping old edges. Every acquired edge is oriented correctly.
Although the second move can increase weight, projecting the walk
through Q shows no visited row is more expensive than F(x).

Keep the original words on **columns**. For a forward round append
its column reachability as before. For a reverse round the relation
to append is

    D(z,x) iff z and x are active and A(F(x),F(z)).

Thus any row acquired by z is available to x. There are still at
most 2^r words. The yes/no tests always use active original columns,
regardless of polarity. They ask whether a word starts and ends in
the tested subtree with an active endpoint. Keep the same definition
of a protected right child C, with parent P and left sibling B.

## Why the reverse round cannot open the cut

Assume the two [cut invariants](../prices/ROUTE_BARRIER.md#a-protected-right-turn)
at the start of the round. Rows in C only reach columns in C.
For any external row y adjacent to x in C, a previous word W has
x in W(C) and W(P) contained in the neighbourhood of y.

Two facts about the traversal are useful.

* Any external row adjacent to a column in C is cheaper than every
  internal row. Indeed it precedes that column and lies outside a
  contiguous subtree.
* Each active external row adjacent to an active column in C also
  sees an active column in B, by applying protection to W. Its
  neighbour there has F cheaper than **every** internal row.

If an active column sees an active internal row, its F is internal
by the first fact. Q preserves both sides of the cut. For an internal
row all candidates are internal. For an external row either it has
no active neighbour in C, or the second fact supplies a cheaper
external candidate than all internal ones.

Consequently neither walk move can go from an external to an internal
row. A column outside C starts outside, so it cannot acquire an
internal row. This proves confinement.

## Recovering the word

Suppose x in C acquires an external row y. On a walk from F(x)
to y take the first external row k. If the walk starts outside,
put z = x. Otherwise the crossing must be a move from F(z) to
its neighbour k, since Q preserves sides. Here z lies in C since
F(z) is internal. In either case

    D(z,x),   k adjacent to z before the round,   A(k,y).

Use the old word W for this edge k,z. Then x belongs to D(W(C)).
Moreover if t belongs to D(W(P)), some active s in W(P) has
D(s,t). Row k was adjacent to s. Hence there is a walk

    F(t) →⋯→ F(s) → k →⋯→ y.

Thus y acquires t as required. The extended word works, and old
edges retain their old words. This proves the induction in either
polarity. The [test count and menu bound](../prices/ROUTE_BARRIER.md#how-many-rows-can-travel-far)
are unchanged.

[DualBarrier.lean](../../LinearMatroid/DualBarrier.lean) verifies the reverse
step, the price bound along walks and the joint induction for arbitrary
round histories, including the word count. Its layout hypotheses encode
the traversal inequalities. The construction of the tree and the
probabilistic menu estimate are written arguments.

[Random sibling orders](../prices/SIBLING_ORDER.md) remove the restriction
to price completions by changing the branching factors. The menu
lower bound there also gives a sharp tradeoff with list volume.
