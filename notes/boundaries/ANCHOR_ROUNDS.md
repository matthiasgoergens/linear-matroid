# Replace the comparison height by a polylogarithm

[Independent batches](../batches/BATCH_DISTANCE.md) supersedes this schedule and
improves both cubic logarithms to squares. The interval hitting and
one-batch arguments below still apply.

Take a comparison transcript P on n labels, closed under transitivity.
For any full cover of its [possible exchanges](../exchanges/SWAP_COMPONENTS.md)
by cuts of total weight C and [range cost](RANGE_CUBE.md) K, write

    F = min(K², K √m, O(K √(C log(2+K)))),

where m is the number of cuts and the third entry uses the absolute
constant from [cut prices](CUT_PRICES.md). Drop zero-range cuts.
F bounds the number of independent promotions in one cube. Previously
we charged one such budget per level of P, up to n levels.

**Theorem.** After O(n) additional deterministic comparisons we can
predict a basis missing at most O(F log³(2n)) true winners on every
compatible input, irrespective of the height of P. We can use a
cover for the refined transcript instead. The additional comparisons
only sort O(n/log(2n)) labels selected from the unweighted order P.
We never locate the other labels against this sorted list.

For example, a linear-cost preparation on every minor yielding
K = O(n^(2/3−ε)) for any fixed ε > 0 would suffice for expected
linear exact optimisation by [prediction and repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
More generally it suffices to have expected F = o(n/log³(2n)),
uniformly over inputs. Sort below a fixed size. A uniform constant
bound on K is unnecessary. Finding such preparations is open.

The central statement is about partial orders alone. After learning
the anchor order, every compatible order and one public reference
order can each reach a common order in O(log³(2n)) batches of
independently legal advances. The common order can depend on the
unknown input. This is enough because the bounds on membership
changes apply to either path.

## Hit intervals and sort just the anchors

Assume n ≥ 2. Put L = ⌈log₂(2n)⌉. Choose at most ⌈n/L⌉ anchors
meeting every open P-interval

    (x,y) = {z : x <ₚ z <ₚ y}

of size at least 4L². Such a set exists. In ⌈n/L⌉ independent
uniform draws the probability to miss one such interval is at most
exp(−4L), and there are at most n² intervals. Remove duplicate draws.
We can find a set deterministically by free search. Sort it and
close P with the extra comparisons to get Q.

Each nonanchor x has an interval of possible gaps in the anchor
list, from immediately after its last known anchor predecessor to
immediately before its first known anchor successor, inclusive.
Use sentinel ends. For x <_Q y both interval endpoints are
nondecreasing from x to y.

**Local height.** The labels able to occupy any one gap have
Q-height at most H = 4L²+2. In a chain of these labels there is
no anchor strictly between the first and last in Q. Consequently
every chain comparison already held in P. Any new comparison
would need a path using an anchor. The open P-interval between the
ends contains the interior chain labels and no anchor, proving
the bound. This argument does not require the anchoring set to hit
every long path in a directed graph.

## The public prediction

Build a balanced binary search tree on the ordered gaps by splitting
at the middle gap recursively. Put each label in the unique shallowest
gap of its interval. Uniqueness follows because the lowest common
ancestor of two distinct equal-depth gaps lies strictly between them.
Write T(x) for this target gap. The target is nondecreasing on Q.
Indeed if x <_Q y and T(y) < T(x), both intervals contain both
targets, contradicting unique minimal depth.

Within a target gap assign levels from 0 by longest chain ending
there, with ties in a fixed public order. Thus each target gap
uses at most H levels. Keep the anchors fixed. This defines the
reference extension. Compute its greedy basis for free.

## Two paths to a common order

Represent the true order by distinct positions a(x) and the reference
order by positions b(x) on one line, placing corresponding anchors
at the same points. Each nonanchor sits in its prescribed gap in
each order. Use distinct positions across orders for different
labels, for example by putting the reference list before the true
list within each gap. These positions are proof devices. Set

    c(x) = min(a(x), b(x)).

This is a legal placement because both a and b increase strictly
on every required comparison. Advance from a to c, and separately
from b to c, moving each label just once. Both schedules use
increasing within-gap level. Their primary keys differ.

* **From a**, process target depths from shallow to deep.
* **From b**, process target depths from deep to shallow.

All labels with the same two keys form a batch, including across
different gaps. No actual order information is needed to specify
the keys. Anchors never move.

To check a batch starting from placement a, the only possible
obstruction is x <_Q y with y moved and x still at a(x) ≥ c(y).
Then b(y) ≤ a(x), since a(x) < a(y). Thus T(y) lies in x's
interval. It is at least the lower endpoint by monotonicity and
at most the gap of a(x). If the targets differ, T(x) is strictly
shallower than T(y). Otherwise x has a smaller level. In both
cases x must already have moved.

From b the obstruction b(x) ≥ c(y) gives a(y) ≤ b(x), so T(x)
lies in y's interval. Now T(y) is strictly shallower for different
targets. The reverse depth order again processes x first.
Consequently every subset of a batch is legal, and there are
O(H log(2n)) batches across the two paths.

## Why a batch pays only once

In one batch let W be the winners at the end that lost at the start.
Every member moved, since a stationary label can only gain predecessors.
For **every subset S of W** move just S to the new positions. All
members of S win. At their new positions they see subsets of their
predecessors at the end of the full batch. All unchosen initial
losers still lose because they can only gain predecessors.

Adding a single move x to S thus gains x, and no other label can
gain. Rank is fixed, so exactly one y is displaced. Sliding x left
by adjacent swaps witnesses xy as a possible exchange in Q, since
the two endpoints are legal and only x changes position.
This proves exactly the cube hypotheses used by both the
[fair-bit](RANGE_CUBE.md) and [price](CUT_PRICES.md) proofs.
Minimality of the moving labels was only one way to ensure those
hypotheses. Hence |W| ≤ F. A cover from P works since Q has fewer
extensions, so no new possible exchanges arise and no ranges grow.
Summing by the triangle inequality through c proves the theorem.

## Simultaneous control of all unions and intersections

There is a second consequence independent of fractional exchange
covers. Write R for winner count range over the **refined** order Q.
For every finite family of sets Aᵢ,

    R(⋃ Aᵢ) ≤ 4 H D Σᵢ R(Aᵢ),      R(⋂ Aᵢ) ≤ 4 H D Σᵢ R(Aᵢ),

where D is the number of depth levels in the gap tree. One set of
anchor comparisons works simultaneously for all choices of families
and matroids on the labels. In particular, we may choose the sets
after the comparisons. This replaces the possibly linear height loss
in [combining crossing cuts](RANGE_UNION.md) by O(log³(2n)).
The doubled cycle there concerns the original transcript and poses no
obstruction to this refinement.

Let T be the union. In a single batch every subset of moves is legal,
so we can choose the order of the moves for the analysis. To bound
an increase in the T count, first advance the members of A₁, then
the as-yet unmoved members of A₂ and so on, finishing with all moves
outside T. In step i nobody outside Aᵢ can gain. Therefore the
increase in T is at most the increase in Aᵢ, itself at most R(Aᵢ).
The final step can only decrease the count in T.

To bound a decrease, advance the outside labels first. Every lost
winner of T is lost in at least one Aᵢ, and none of those sets gains
a winner during this step. The decrease is at most Σᵢ R(Aᵢ).
Advancing the inside labels afterwards cannot decrease the T count,
since the complement cannot gain and basis size is fixed. This gives
the same absolute bound in both directions. The two paths for each
order have at most HD batches each. Joining any two orders through
the reference costs at most 4HD batches. Complementation gives the
intersection inequality.

[AnchorUnion.lean](../../LinearMatroid/AnchorUnion.lean) proves the absolute
one-batch bound for lists of arbitrary length from the greedy rank
interface and legality of all intermediate placements.

## Checks

[AnchorRounds.lean](../../LinearMatroid/AnchorRounds.lean) proves legality
of arbitrary subsets under the round condition, the two schedules
from the interval and depth properties, validity of the common
placement, and the greedy membership and one-move monotonicity
lemmas. The anchor hitting argument, tree construction, transfer to
the cut-price inequality and total comparison accounting are written
proofs. The Lean positions use natural numbers, which suffice by
numbering the combined order of all positions.

[scripts/check_anchor_rounds.py](../../scripts/check_anchor_rounds.py) enumerates every
subset in each batch on 2,000 random ten-label binary instances,
including movements across several gaps in one batch. It uses
arbitrary anchor sets to stress the schedules independently of
the hitting lemma.
