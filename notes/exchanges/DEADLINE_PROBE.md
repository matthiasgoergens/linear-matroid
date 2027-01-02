# Two endpoints and any number of predecessors

[Rank-only pair search](RANK_PAIR.md) now solves endpoint choice on arbitrary matroids.

[Pair search](PAIR_ROUTE.md) solves the endpoint choice in expected linear comparisons for represented matroids.

A [deadline tree](DEADLINE_TREE.md) allows one row to use another.
Here a row can use **every** available predecessor simultaneously.
Instead of specifying the predecessors, name at most two exceptional
coordinates. The algorithm finds the best deadline using those
coordinates and recovers a concrete spanning set at that price.

## The question

Minimise with reference basis B of rows and complement O of columns.
Use the dual for spans and maximise in that dual. Suppose we have
current prices d ≤ p, where p denotes the true prices, and d = p
on O. We also have the following from the preceding
[deadline solve](THIRD_DEADLINE.md#one-solve-and-unweighted-exchanges).

* A strict dual order refining d, processing higher prices first.
* A maximum dual basis A in this order.
* For every row x, a spanning explanation using known predecessors
  in this order and at most two coordinates of O.

Use the order with the column **first in the dual** at each tie,
before the tie recovery used to report primal winners. Every price
is a pointer to an original price. Comparisons of current prices
cost at most one true comparison.

For a request (x,F), where x is a row and F ⊆ O has size at most
two, find the largest t ≤ p(x) satisfying

    x ∈ cl(F ∪ {a : d(a) ≥ t}).

The answer is at least d(x), since the prefix then contains x.
Only a strict improvement needs a new explanation.

**Theorem.** For m requests, expected O(n+m) comparisons suffice to
answer all requests, move every row to its best returned price, and
report every primal column that can win first in its new tie group.
All previous reports persist. The requests can depend on the
transcript so far. A constant number of rounds of linear size costs
expected linear comparisons.

## Three batches of minima

For each request force F to the front of the old dual order. Start
with A. Insert the first forced label if absent, dropping the lowest
priority member of its fundamental circuit other than itself. Do
the same with the second, protecting the first. All forced labels
fit since O is independent. A label already present needs no swap.
This is the usual greedy update: remove the label from the order
if it was absent from the answer, then insert it first. Until the
last other circuit member the old greedy prefix plus the new label
is independent. Thereafter the prefix spans are unchanged. Moving
a selected element earlier preserves the basis. Thus the result
A_F is optimal in the forced order. Each insertion step across all
requests uses one batch of [shared extrema](../../THEORY.md#verification-and-sampling).

Let S be the fundamental support of x on A_F, taking {x} for a basis
member and the empty set for a loop. The answer is

    min(p(x), min {d(a) : a ∈ S−F}),

with empty minimum infinity. Indeed F together with the labels of
price at least t forms a prefix of the forced order. The part of
A_F in that prefix spans it. A subset of A_F spans x exactly when
it contains S. A third batch of minima gives all these values and
S itself is known by rank tests. The threshold calculation works
for larger F too, at a cost of one insertion batch per position.

## Why all moves can happen at once

Write d' for the new prices (retain the old one if there is no
request). In the dual break new ties by the **old strict dual
order**. For x moving strictly later in primal price, every a in
its chosen S−F satisfies

    d'(a) ≥ d(a) ≥ d'(x) > d(x).

Thus a still precedes x in the new dual order, even at equality.
Rows that did not move keep their old explanations since old
predecessors of a stationary row still precede it. These comparisons
are certified by the construction. The new dual order still puts
the column first at ties. Store tie ranks by restricting the old
tie breaker within equal old prices, comparing old price pointers
when necessary. For a constant number of rounds the cost per
comparison remains constant.

Run the [two forests](../graphic/PREDECESSOR_FOREST.md) on O again,
then use [tie recovery](THIRD_DEADLINE.md#one-solve-and-unweighted-exchanges).
Earlier primal prefixes at columns can only shrink, so previous
reports persist. The [matching bound](THIRD_DEADLINE.md#how-many-changes-can-it-miss)
continues to hold with the test d'(x) < p(y) for an exchange at G.

## A separation from every pair of rows

Use binary dual coordinates. For s ≥ 3 take 2s coordinates in
disjoint pairs P_i and one private coordinate u_ij per i < j.
Let k = 2s + binom(s,2). O is the unit basis. The k rows are

* a copy of every unit on the first 2s coordinates, and
* one vector x_ij with support P_i ∪ P_j ∪ {u_ij} per pair of indices.

In primal prices place the first 2s columns first, the private
columns next, and the rows last. The rows form a dual basis, so
every column wins in the primal.

Direct deadlines certify exactly 2s columns. Even **all** links
in the pair algorithm give exactly that many. For a difficult row
x_ij its support on the first 2s positions has size four. It differs
there from each unit row on at least three positions and from
another difficult row on at least four. In binary coordinates any
support explaining one row by another must include their symmetric
difference. Thus every incoming link to x_ij has capacity at most
the last of the first 2s prices. In decreasing dual price the unit
rows come first, then all private columns, before any difficult
row or any of the first 2s columns. The unit rows span the first
2s coordinates, and the private columns are independent modulo them.

Now request just (x_ij,{u_ij}) for each difficult row. The unit rows
kept their true prices. Together with u_ij, four of them span x_ij.
Every deadline can reach at least the minimum row price. All k
columns are now certified. In the reversed dual the transposed
matrix has singleton rows for the private indices. Each remaining
row can similarly request its own coordinate, using all required
singleton rows. This certifies the other shore too.

## Scope

[Lean](../../LinearMatroid/DeadlineProbe.lean) proves the threshold
equivalence from forced optimality and the priority inequality.
The insertion algorithm, forest assembly and family are written
proofs. The [checker](../../scripts/check_deadline_probe.py) uses
direct binary spans at every candidate improvement in 1,000 random
instances. It verifies the new predecessor reduction by greedy and
checks the separation family for s from 3 to 12. It sorts for the
oracle calls.

The main gap is choosing F. Trying all pairs for every row is far
too expensive with this analysis. Even the best pair need not raise
the price if the old prefix offers too few dependencies. The method
does not establish linear comparison complexity for arbitrary matroids.
