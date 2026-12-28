# How many rival patterns fit in fixed trees?

[Shared representatives](../trees/SHARED_REPS.md) give exact expected
O(n log₂(2+kK)) comparisons for fractional exchange-edge covers
of width k and total weighted tree size Kn. This removes both the
log of log-star and the need for a per-label load bound.

The [fractional edge condition](RIVAL_BLOCKS.md) allows different
trees for each exchange, fractional weights, and different subgraphs
after seeing the entire optimum. It still has a quantitative limit
on binary matroids. The important limitation is fixing the trees
before seeing the order.

Use the [hidden translation](../adaptive-tests/SHIFT_PAIRS.md) on 12r labels with
r = 3^d. In the promised order, early selectors and mates contract
to leave independent private pairs

    L(i,c), R(i+u,c),       i in (Z/3)^d, c in {1,t},

after deleting late selectors. The shift u can be arbitrary. Both
original halves are supplied bases. Fix c=1 and take all left targets
cheaper than their partners within their consecutive pairs. The
exchange graph of the original optimum induced on these 2r targets
is precisely this directed matching. Indeed the early labels are
independent, they all win and the targets then fill the rank. Thus
exchanges on targets are exactly those after contraction.

## The price of public layouts

Suppose one weighted tree family with load at most integer K ≥ 1 and
directional triangular length at most k ≥ 1 covers the target arcs
at unit weight on each of s different shifts. We need coverage only
on these 2r labels. Then

    s ≤ 32 k K².

Restrict every tree to those labels, suppressing unary nodes. The
selected graph restricted to these labels is a submatching. Every
cut crosses at most 2k chosen edges for each shift, since in either
direction the whole list is triangular in any order.

Cut a tree of m leaves into blocks smaller than 2t using at most m/t
cuts as in [the upper bound](RIVAL_BLOCKS.md). Summed over all s
shifts, at most mt internal edges can be covered because each possible
pair belongs to only one shift. External edges cost at most 2ksm/t.
Sum with the tree weights, using total volume at most 2rK. This gives

    rs ≤ 2rK(t + 2ks/t).

Take t=8kK and rearrange. In particular a fixed family covering every
basis needs load Ω(√(r/k)). For real K one can round up. This also
rules out bounded load and width for the more restrictive circuit
and bundle hypotheses.

## A matching construction for the target task

It suffices to use load O(1 + √(r/k)) to cover all **target pairs**
under the promise. This construction makes no claim to cover every
exchange at arbitrary bases of the larger matroid.

Write the translation group as A × B × C with |C| the largest power
of three at most min(k,r) and the other dimensions differing by at
most one. For each a in A and b in B make one tree containing every
left label with first coordinate a and every right label with second
coordinate b. Any binary shape works. Use separate families for the
two multipliers. Each left label occurs |B| times and each right
label |A| times. For a given shift, the first two coordinates of a
left endpoint paired within that tree are fixed. Thus exactly |C|
matching edges are in the tree and they qualify at width k in either
orientation. Every target edge is served once.

## Paying to choose the trees

Take b independent shifts in disjoint copies. Any single layout,
even mixing copies, succeeds on at most (32kK²)^b shift vectors,
by restricting to each copy. A menu of 2^a layouts covering every
vector therefore needs

    a ≥ b log₂(r/(32kK²)).

The same counting bound for uniform independent shifts gives success
probability at most 2^a(32kK²/r)^b even with randomised selection
using an a-bit message. Fix shared coins before counting. This
includes an adaptive prefix of a comparisons used to choose the
layout, with no credit for already covered edges. At fixed k,K take
a sufficiently large fixed r to require linear preliminary information.

Conversely one can reveal some coordinates of each shift first.
Group left and right labels by these coordinates, matching their
prefixes by the revealed translation. Apply the product construction
inside each matched pair of groups to the unrevealed coordinates.
This gives the stated tradeoff up to constant factors in the load
and additive O(b) bits for rounding when choosing the number of
coordinates. The promised selectors even reveal each coordinate in
two comparisons. Thus this obstruction concerns fixed comparison
plans. It does not rule out linear adaptive optimisation.

[Lean](../../LinearMatroid/RivalBlocks.lean) checks the last arithmetic
step in the layout bound. [The existing binary test](../../scripts/check_shift_pairs.py)
checks the underlying matching minors for dimensions one through three.
The tree counting and product construction are written proofs.
