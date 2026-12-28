# Comparing through hidden landmarks at every scale

For interval quotas, one deterministic linear preparation leaves a
specific obstacle. A long feasible exchange can remain unresolved only
when its two endpoints are **close in a hidden tree**, up to one small
exceptional set. This holds simultaneously at all spatial scales. The
tree depends on the weights. We neither construct it nor know the
exceptional set.

The main point is the quantifier on the landmarks. Even after seeing
the transcript and the true order, we can choose where to put them.
We pay for rounding the weights **once**, however many scales we use.

## A tree of closure times

Minimise with strict priorities, using public tie breaks. Give slot x
time t(x) equal to the first greedy prefix length spanning x. Loops
get zero. Winners b have t(b) = w(b), their weight rank, and losers y
have t(y) < w(y). Build a tree on a public line of slots. Make all
positions of maximum time one node, and recurse on the intervening
runs including both ends. A node can thus own several positions.
Its subtree is an interval. Times decrease strictly down paths.

For any matroid defined by upper quotas on intervals, every feasible
exchange b → y at the optimum has b below y in this tree, allowing
equality of nodes. Indeed the fundamental circuit minus y is exactly
the set of its exchange partners. The prefix first spans y when it
contains all those partners, since the greedy prefix spans the same
set as its winners. A quota violated by the circuit contains all of
it by minimality, and its bound is the number of partners. Hence that
whole interval is spanned by time t(y). In particular every position
between b and y has time at most t(y), proving the assertion.

## Simultaneous theorem

Fix ε > 0. Use scales L = 2^j through the first L with 2^L ≥ n,
starting at a sufficiently large fixed power depending on ε (use at
least one scale). Deterministic Oε(n) comparisons suffice for the
following guarantee. In **any** compatible order choose **any** such
tree of times, even unrelated to a matroid, and at each scale choose
at most n/(Lj⁴) marked nodes. There is one Z of size at most εn.
Outside Z the transcript certifies b < y whenever at some scale

* b and y are at layout distance at most 2^L,
* a mark v lies on the inclusive path from b up to y, and
* w(b) ≤ t(b) and t(y) < w(y).

Times here are integers from 0 to n. All choices are hidden. In
particular each scale can target a different collection of exchanges.
The model allows expensive unweighted computation.

A useful consequence is obtained by marking bottom up. Count nodes
in a subtree, resetting to zero whenever the count including the
current node reaches Lj⁴, marking that node. Each mark consumes Lj⁴
fresh nodes. Every component after removing marks has fewer than Lj⁴
nodes. Thus outside Z an unresolved feasible exchange of distance
d has at most Oε(log(2+d) · log⁴ log(4+d)) nodes on its path. In each unmarked
component there are also fewer than Lj⁴ **winners**, since a time
belongs to at most one winner. One can alternatively count positions
instead of nodes. The guarantee then bounds the total positions in
each remaining component, including side branches.

## Two prices and the cost of describing them

At L include also all marks from larger L, giving k ≤ 2n/(Lj⁴).
Call the ancestors of these marks, including themselves, active.
On the low side give each position the time of its nearest marked
ancestor, default n. On the high side give each **active** position
the maximum time of a marked descendant. Here and below ancestry
includes equality. A required pair has

    w(b) ≤ low(b) ≤ t(v) ≤ high(y) < w(y).

Both price lists have extensions with at most 4k+1 runs in layout
order. For low prices overlay the k marked subtree intervals, deepest
taking precedence. For high prices retain the marked nodes and all
nodes with at least two active children. There are at most 2k such
special nodes by counting leaves in the active tree. Every other
active node inherits its unique active child's value. For each
special node take the interval of the subtree rooted at the top
of its incoming chain of nonspecial active nodes, including the
special node itself if the chain is empty. Paint this interval with
the special value, deeper intervals overwriting earlier ones.
This agrees everywhere active. Inactive positions have no high
obligation. With no marks use a constant.

## Buying the comparisons

Prepare upper and lower packs on every aligned dyadic cell, padding
on the right with empty leaves. At height h use capacity
q_h = 2^floor(max(0,h−H)/2) for a large fixed H. For upper packs
merge child lists by increasing maximum, then concatenate greedily to
capacity. For lower packs reverse the order and use minima. Store
all levels. The representatives bound every member by transitivity.
Two consecutive output packs together exceed capacity, so a full
cell has O(2^h/q_h) representatives. The merges cost O_H(n) in total
by summing the geometric tail.

At L take aligned cells of length the next power of two at or above
j⁸, with capacity q = Θ_H(j⁴) once j is large. Keep the final cell
with padding. Charge every label in a cell containing a run boundary
of either list in its interior to Z. This costs O(n j⁴/L) per scale.
For sufficiently small n just sort. Otherwise these cell sizes never
exceed n or 2^L. Several scales may use the same cells.

Use two grids of windows of length 2^(L+1), offset by 2^L, clipping
at the ends. Each cell belongs to one window per grid. Every requested
pair is together in at least one window. Within each grid use **one**
[price search](../prices/PRICE_CHAIN.md#1-insert-only-at-forecast-slots) on
the pack representatives, ordered lexicographically by window then
weight, breaking copy ties publicly. Cross-window tests are free.
There are R = O_H(n/j⁴) copies. Give upper representatives their
cell's low price and lower representatives its high price. Translate
a price to the gap after all copies in that window of weight rank at
most the price, adding the window offset in copy count. Within each
window there are O(L) bits per gap. We need only

    O((k + 1 + n/2^L) L) = O(n/j⁴)

bits for the two lists together. Indeed transmit the first two gaps
in each window and each subsequent change with its within-window
cell index and new gap. For a mixed cell use the first position's
prices. Clip counts using a fixed public upper bound on k. Equivalently
encode each change by its absolute cell index *within* its window,
using a continuation bit per change and a terminator per list.
For the last scale L < 2 log₂ n for large n, so the additive L fits.

Sections 1–3 of the price search with budget parameter j² use
O_H(n/j²) comparisons and except O_H(n/j⁶) copies certify
all low-to-high comparisons separated by the assigned gaps. This
uses only the endpoint inequalities on requested edges. Put all
members of exceptional packs in Z, at cost O_H(n/j²). A strict
comparison between copies implies the corresponding weak comparison
of labels, sufficient since b and y are distinct. Summing over
geometrically increasing L costs O_H(n) comparisons and arbitrarily
small linear loss by starting sufficiently late.

## The rounding issue

Even a constant price in a cell can straddle **many** final packs.
The members of different packs need not be sorted. Charging all
rounding losses afresh at every scale would spoil the theorem.

Call an unmixed cell good. At each dyadic node u consider the good
selected cells containing u, over all scales. Use the **finest**
one (smallest L, resolving equal sizes by this same rule), if any. Write A(u), B(u) for its low and high
prices. For a low client b in a good requested cell, walk up from
b to that cell. All along the walk A(u) is at least w(b), since
the finer mark set only adds ancestors. Going upwards A can only
increase. If the final upper representative exceeds the requested
low price, charge b where its representative first exceeds A(u).
The child maximum was at most A(child) ≤ A(u), so one consecutive
output pack at u straddles this threshold. Charge at most q_h.

For a high client y, it is active at the requested scale and stays
active at every finer scale. Thus every B(u) on its walk is strictly
below w(y), even though the arbitrary extensions off the active tree
need not be monotone. Going upwards B can only decrease **along this
walk**. If the final lower representative is at most the requested
high price, charge where it first drops to or below B(u). The child
minimum was strictly above B(child) ≥ B(u). Again only one output
pack straddles the common threshold at u. At singleton capacity no
crossing is possible in either direction.

All charges together cost at most 2N Σ_{h>H} q_h/2^h for padded
length N < 2n. Choose H first, then the starting scale. After these
exceptions the representative comparisons prove the claim.

## What remains

A path can be short while enclosing a huge subtree off the path.
For example consecutive nested pairs read inner pairs first, with
one winner per pair and quota half on each pair's enclosed interval.
The two endpoints of a pair have **the same closure time**. The
path may have just one node at arbitrarily large layout distance.
This is a limitation of the path-length corollary, not a lower
bound for the comparisons or for the full landmark theorem.

To get linear exact optimisation it would suffice on each minor to
hit a constant fraction of any linear-size matching of unresolved
reversals with these budgets. Use the theorem with smaller ε than
that fraction times the target error, then [repair](../repair/PREDICT.md).
A tempting alternative is to guess an approximate partition and
recurse in compressed layouts. The one-time rounding argument needs
nested activity for the same tree. Changing the reference basis in
the recursion does not automatically preserve that invariant.

## Checks

[Lean](../../LinearMatroid/Landmarks.lean) verifies the extrema, separation,
first crossing with moving thresholds and uniqueness of a straddling
pack. The tree, price encoding, algorithm and summations are written
proofs. [The checker](../../scripts/check_landmarks.py) tests the exchange condition
by an independent job assignment oracle on 500 instances and exercises
the price painting and rounding on those and 1,000 random time arrays.
It deliberately uses small cells and large packs. It does not implement
the price search or test the asymptotic bound.
