# Two positions per label

[Eight exceptions can force linearly many false pairs](SLOT_BARRIER.md).
Even cheap recursive rank splits and a choice of either direction
cannot rescue exact avoidance. The example has a perfect matching.

Suppose we want to match labels chosen by one greedy scan to labels
chosen by another. We can design an auxiliary scan separately for
each obstruction to a matching. This distinction matters even in
dimension five.

## A matching theorem for two matroids

Take matroids A and B on X ⊔ Y, with X a basis in A and Y a basis in B.
Write x = |X| and y = |Y|. Let d be the maximum symmetric difference
of their greedy answers over **common** strict orders. At most
w = (d+x−y)/2 labels win only in A in any such scan.

Draw an A edge between t in X and u in Y when X−t+u is a basis in A.
Draw a B edge when Y−u+t is a basis in B. Fix **any** order of X,
numbered from 0. Give u two possible positions among the X labels.

* Early is just before its first B neighbour, or at the end if none.
* Late is the later of early and the gap just after its last A
  neighbour. Use the initial gap for the latter if none.

Write I(u) for the X labels crossed in moving from early to late.
For a set S ⊆ Y form two undirected component partitions.

* Rows use A edges tu with t in I(u).
* Columns use B edges tu with t in I(u) and **u in S**.

Call (t,u) a slot pair if t is in I(u) and the labels share both a
row and a column. They need not be adjacent in either graph.

**Theorem.** If D ⊆ X and D × S contains no slot pair, then

    |D| + |S| ≤ x + 2d.

Consequently the slot graph built with S = Y has a matching of size
at least y−2d. Indeed, shrinking S only removes column edges. Apply
the theorem to the complement of a minimum vertex cover and use
Kőnig's theorem.

### Proof

Colour columns independently red or blue with equal probabilities.
Place blue members of S late and everyone else in Y early, breaking
ties within gaps arbitrarily. Run both greedy algorithms on this order.

1. Every late blue member of S loses in A. All its A neighbours
   precede it, and they span it by its fundamental circuit.
2. Every red member t of X loses in B. Each B neighbour u starts
   before t. Moving u across t would require a blue member of S
   with t in I(u), putting the two labels in the same column.
3. In A every improving exchange from X lies within a row. Indeed,
   u can precede an A neighbour t only if t lies between the first
   B neighbour and the last A neighbour, inclusive. Thus the
   [zero crossing lemma](IMPROVING_CUTS.md) computes each A decision
   exactly inside its row, contracting exterior X and deleting
   exterior Y.

For t in D, force its own column red. The predecessors of t in
its row cannot increase. A new one would have to cross t, belong
to S and share both parts with t, contrary to the hypothesis.
In fact these predecessors stay fixed here. Just containment
suffices since a rank increase persists on a smaller predecessor set.
So the expected number of A winners in D is at most twice the
expected number of red A winners there, by conditioning on all
other coins.

Write N = X ∖ D, and let W be the A winners. Counting the x winners
using item 1 and allowing every blue member of N gives

    |D| + |N_red| ≤ |W ∩ D| + |W ∩ N_red| + y − |S| + |S_red|.

By item 2 the two red winner counts on D and N sum to at most w.
Taking expectations therefore gives

    |D| + |N|/2 ≤ 2w + y − |S|/2.

Substitute |N| = x−|D| and 4w = 2d+2x−2y. This proves the claim.

## Returning to the original orders

In [robust disagreement matching](ROBUST_CELLS.md), remove the common
decisions of two greedy orders P,Q by contraction and deletion. This
leaves complementary bases of size n. Remove k exceptional labels,
g from the first basis and h from the second. Fix their memberships
according to the first basis to obtain A and according to the second
to obtain B. The surviving basis labels form X and Y respectively.
The fundamental graphs are induced. Both greedy answers on any
common order lie in the greedy answer of the ordinary restriction
(removing contractions can only help a winner). Hence their union
has size at most n and d ≤ 2n−x−y = k.

The target graph has original rows from A edges with u before t in Q,
and original columns from B edges with t before u in P. A target pair
shares both original parts and satisfies both order inequalities.

**Test.** For each target-free rectangle D × S, choose an X order
such that the rectangle contains no slot pair. We may also swap
(A,X,D) with (B,Y,S) separately for each rectangle. Then every
target-free rectangle has size sum at most max(x,y)+2d. Taking
the complement of a minimum cover gives at least

    min(x,y) − 2d ≥ n − max(g,h) − 2k ≥ n − 3k

disjoint target pairs. Using only X orders gives y−2d. These orders
are proof witnesses. Finding them by exhaustive search would give
no useful bound on machine time.

The same argument works in the leaves of a [rank split](RANK_SPLIT.md)
of total price p. Each passing leaf leaves at most |x−y|+4d ≤ 5d
unmatched labels, counting both shores. Summing and including the k
exceptions loses at most (k+5(k+2p))/2 = 3k+5p pairs.

### A sufficient condition with one order

If P and Q agree on X, use their common order. Every t in I(u)
comes no later than an A neighbour in P and no earlier than a B
neighbour in Q. Since X wins in A under P and Y wins in B under Q,
we have t before u in P and u before t in Q. Thus the new parts
refine the original ones and every slot pair is a target pair.
There is no constraint on agreement within Y.

More generally, impose just the following precedence constraints on X
for each u in Y.

* Put each A neighbour before every X label following u in P.
* Put each X label preceding u in Q before each B neighbour.

If these constraints are acyclic, any topological order gives the
same conclusion. A label violating either desired inequality would
lie strictly outside I(u).

### Why allow different orders?

Take X to be the five binary unit vectors numbered 0 through 4,
with bit 0 least significant. Labels 5 through 9 are the vectors
encoded by 12, 26, 9, 21, 2 respectively. Use the same binary
matroid on both sides, without exceptions, and orders

    P = 3 2 1 5 4 6 9 0 7 8
    Q = 5 9 8 1 7 4 6 2 3 0.

[Exhaustive check](../../experiments/two_slots.py) tries all 120 orders
on each shore. Every one produces some non-target slot pair with
the whole opposite shore sampled. Yet every target-free rectangle
passes the separate test. This separates two proof criteria even
though perfect matching for identical matroids was already known.

Run `python3 experiments/two_slots.py` for that example and a seeded
search. Of 6,000 same-matroid cases in dimensions 4–6, ten needed
the separate test. Of 8,000 cases in dimensions 3–6 with separately
generated supports, seven needed it. All these random cases passed. The latter cases
need not arise from deleting exceptions in one matroid. The search
tests the order criterion alone.

## A rectangle defeating both directions

The separate test still fails in general, even in one strong component.
Here is a binary example. Take the eight unit vectors as the first
basis. Give the second basis by these bit rows, least significant bit
first in the coordinate numbering.

    M     = 67 105 66 148 140 40 95 156
    M⁻¹   =  5  35 89 136 144 168 39 193

Remove the last three labels on each side as exceptions. Label the
surviving unit vectors 0–4 and the surviving rows 5–9. Use

    P = 3 2 9 4 8 0 6 1 7 5
    Q = 6 5 1 7 0 8 3 9 4 2.

Extend P by putting exceptional unit vectors first and exceptional
rows last. Do the reverse for Q. The first five rows masked to five
bits give the A supports (3,9,2,20,12) and the inverse gives the B
supports (5,3,25,8,16). Every support precedes its outsider in the
corresponding order, verifying the claimed bases. Orient A edges
from X to Y and B edges back. There are cycles

    0 → 6 → 1 → 7 → 0       and       8 → 3 → 9 → 4 → 8.

Label 5 links both ways with 0, and 2 links both ways with 8.
The arcs 3 → 6 and 5 → 2 join these pieces in both directions.
The original target pairs are exactly

    (0,5) (1,5) (3,5) (2,8) (2,9).

Hence D = {0,1,3,4}, S = {6,7,8,9} is target-free.

For **every X order**, 0 and 1 share a row through 5, since 5
has both as both kinds of neighbours. If 0 precedes 1, I(7)
contains both, so 7 shares a row with 1 and a column with 0.
This gives the slot pair (0,7). If 1 precedes 0, I(6) contains
both and we get (1,6). For **every Y order**, interchange the
roles of the two graphs and replace (0,1,5,7,6) by (8,9,2,4,3).
We get (8,4) or (9,3) in the transposed rectangle.

The [checker](../../experiments/two_slots.py) verifies both directions.
This defeats exact avoidance. It does not contradict robust matching.
In particular, if deleting s labels from a rectangle makes the test
pass, the same cardinality bound holds with additive loss s, just
by applying the theorem to the smaller rectangle. The [larger construction](SLOT_BARRIER.md) shows that s can be
linear in the ground size even after cheap rank splits.

[Lean](../../LinearMatroid/TwoSlots.lean) checks predecessor containment,
rank monotonicity, the two loss tests given spanning supports, the
averaging inequality given the pointwise count bounds, and the
two-case obstruction given its local incidences. The component
reduction, derivation of the count bounds, matching argument and
applications above are written proofs. Even a general robust matching
theorem would still leave the algorithmic question of how to choose
useful comparisons.
