# Charging the enclosing interval can lose a full logarithm

Fix a public layout. To explain a matching of reversed pairs by
[local prices](PRICE_BRIDGE.md), group pairs arbitrarily. For each
group choose a containing layout interval I and cover the endpoints
by k lists on which prices are monotone in layout order. Either
direction is allowed per list. A pair b,y oriented cheap first in
the first order requires

    w(b) ≤ p(b) ≤ p(y) < w(y).

Charge k|I|. Choices can see both complete orders.

**Theorem.** For infinitely many n there are laminar interval quotas
and two orders whose optima differ by n/4 winners. Every description
of m inverted pairs in the given layout costs Ω(m log n). Describing
all n/4 costs Θ(n log n). The lower bound even allows selecting just
one endpoint per pair to put on the lists, retaining the same price
constraint for the pair.

This is a limitation of whole-span accounting in a fixed layout.
The optimum is easy. One comparison inside each pair distinguishes
the local choices on this family. No assertion is made for a different
layout or after adaptive preprocessing eliminating these inversions.

## The layout and orders

Take a complete binary tree of 2h levels of nodes, depth d from 0
through 2h−1. At each node put

    t_d = 2^(2h−1−d)

nested pairs around its two children. In layout order place the
left endpoints, the entire left subtree, the entire right subtree,
and the right endpoints in reverse pairing order. The subtree size
is 2t_d(2h−d). Thus n = 2h·4^h. Give each interval enclosed by a
pair, including both endpoints, quota half its size. These intervals
are laminar. A set choosing one endpoint per pair is a basis.

Read both orders from deepest level to root. Within depth d index
nodes from zero in layout order and visit in order of their d-bit
reversed indices. Within a node visit pairs innermost first. Read
the endpoints of each pair consecutively, left then right. In the
second order reverse each individual pair at depth d < h only.

Greedy always takes the first endpoint of each pair and rejects
the second. Any partial choice of at most one per pair extends to
a transversal. The second endpoint would exceed the quota of its
own interval since all inner pairs have contributed one already.
Only the top h levels have inversions. They contribute n/4 pairs.
Both endpoint prices of a reversed pair are forced to its first
rank, since its endpoints are consecutive. Hence every monotone
list sees the same relative order of distinct pairs as the first
weight order, or its reverse.

## Why one list has low density

Consider a single interval of length s and restrict attention to
reversed pairs contained in it. At a contributing depth d write
t=t_d. Every pair of a node encloses both children, so its length
is at least 2t(2h−d−1) ≥ 2ht. The contributing node indices
differ by at most s/(2ht) between the extremes. Indeed every node
from the first to the last contributes at least the whole central
region between its two endpoint lists to the span, whether or not
any of its own pairs were selected.

Let T be the largest t represented, so T ≤ s/(2h). For
t = T/2^j take k = 2^floor(j/2). We have j ≤ d. Write the node
indices as consecutive rows of k columns, with column number the
last log₂ k bits. Reversing the d bits makes the reversed column
number the leading bits. Thus distinct nodes visited by a single
monotone list trace a path weakly increasing in row and monotone
in reversed column. Flip the latter coordinate for descending lists.
The number of visited cells is at most the number of rows plus
the number of columns since the coordinate sum strictly increases.

There are at most s/(2htk) + 2 rows. Each cell supplies at most 2t
endpoints. So the list length at this depth is at most

    s/(hk) + 4t + 2tk.

Sum over j ≥ 0. The three sums are bounded by 4s/h, 8T and 6T
respectively. Thus a list takes at most 11s/h endpoints. Summing
over groups gives a bill of at least mh/11, with h = Θ(log n).
Conversely each node's own pairs take two lists on its subtree.
Total subtree size at each depth is at most n, giving O(nh).

[Lean](../../LinearMatroid/PriceSpan.lean) checks forced prices, digit
concatenation, dominance by the leading digits, the grid path bound
and a span calculation. The construction and summation are written
arguments. [Checks](../../scripts/check_price_span.py) run quota greedy through
h=5 and examine all tight spans through h=3.
