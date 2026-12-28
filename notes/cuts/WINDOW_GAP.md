# Why disjoint reversible windows miss nested uncertainty

The [window lower bound](LOCAL_CUT.md#after-adaptive-comparisons)
can be arbitrarily far below the best possible prediction error,
even for a direct sum of parallel pairs and a series-parallel comparison
order. This rules out using small window cost alone as a stopping test
for [prediction repair](../repair/PREDICT.md).

Each pair has endpoints x and y. Greedy takes whichever is cheaper.
In any disjoint window schedule, the total connectivity W of that
schedule counts exactly the pairs split between opposite sides of the
same window. This follows by adding ranks separately for each pair.
Write W_max for the maximum over schedules.

## Construction

Take branching b ≥ 2 and height h ≥ 0. At height zero use b pairs,
one chain of x endpoints and a separate chain of y endpoints in
reverse index order. At height h > 0 make b groups of w = b^h fresh
pairs each, and b disjoint children of height h−1. Form two parallel
parts with no comparisons between them.

* In the first part put the x endpoints of group 1 in a chain,
  then the whole first child, then the x endpoints of group 2,
  then the whole second child, and so on through child b.
  Everything in each piece is cheaper than everything in the next.
* The second part is a chain of all the new y endpoints in reverse
  group order and reverse index order inside groups.

The two parts are a parallel composition **of orders**. Only the
individual pairs are parallel elements of the matroid. These orders
can be actual comparison transcripts using only linearly many
comparisons. A height-j node has two minima and at most j+2
maxima. Joining consecutive pieces at that node costs O(b(j+2))
comparisons in total beyond building its chains. Summing over
b^(h−j) nodes per height gives O(b^(h+1)) joins and O(m) chain
comparisons.

There are m = (h+1)b^(h+1) pairs, equally many per level. Listing
the first part before the second at every node makes every x win.
Reversing these choices makes every y win. Hence the two optima
are disjoint and the minimax expected loss is exactly m/2. The
lower bound follows by averaging the two inputs, and a fair guess
per pair attains it.

## Counting windows

Call a group active if at least one of its pairs is split by a window.
Suppose i < j are active and pick one split pair from each. Their
x endpoints occur in increasing group order while their y endpoints
occur in decreasing group order. Since a split pair occupies one
window, both pairs must occupy the **same** window. Every label of
child i lies between the two x endpoints. It must be in that window
and on the same side as the first x, since comparable labels cannot
be on opposite sides. Thus child i contributes zero.

Write F_h for the maximum score at height h. We have F_0 = b.
If t > 0 groups are active then at least t−1 children contribute
zero. Each child on its own can score at least w by splitting its
two top parts. Thus each active group except the last costs at least
as much potential child score as it earns. Including the t = 0 case,

    F_h ≤ b F_(h−1) + b^h.

Equality holds. Process the first b−1 groups of x endpoints and
their children in sequence, using optimal child schedules. Split the
last x group against the last y group in one window. The last child
and the remaining y endpoints can now be processed independently.
Consequently

    W_max = (b+h)b^h,      W_max/m = (b+h)/(b(h+1)).

Set b = h ≥ 2. The window lower bound is only 2/(h+1) times the
minimax loss. Nevertheless comparing each pair once solves the
instance. This is a limitation of the uncertainty measure, with
no superlinear comparison lower bound implied.

[WindowGap.lean](../../LinearMatroid/WindowGap.lean) proves the upper
bound and pair count by induction. Each endpoint is assigned a window
number and a side. The proof uses only the order constraints needed
to trap children, so it applies even to schedules satisfying just
those constraints. The realising orders and matching lower bound
are given above.
