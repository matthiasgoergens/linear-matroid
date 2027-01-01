# Passing a cut through a block in any order

A block boundary can have large [layout deficit](LAYOUT_SLACK.md)
because many exchanges cross it. We can tolerate arbitrarily many
such exchanges between neighbours if few independent exchanges
reach **past** an intervening block.

Partition the labels of any matroid into an ordered list of blocks
B₁,…,B_m. Let A_i contain the first i blocks. Use a strict cheap-first
order, write G for the minimum basis and put d(X) = r(X) − |G ∩ X|.

For block i define the hidden width

    h_i = min { d(Z) : A_{i−1} ⊆ Z ⊆ A_i },      h = max_i h_i.

The cut may include **any subset** of the block. Use zero for
out-of-range widths. The two end widths are always zero.

**Theorem.** Solve the m three-block windows. In window i contract
everything before block i−1, keep blocks i−1 through i+1, and delete
everything later, truncating at the ends. Given these answers the
exact global optimum costs expected O(n · 13^(4h)) additional
comparisons. No widths, hidden cuts or bounds are supplied.

Consequently bounded h and linear comparison algorithms for the
window minors give linear comparisons overall. The windows have
total size at most 3n. More generally, if every window has size at
most b, the [general solver](../general/FUTURE_TREES.md) gives cost

    O(n [L(b) + 13^(4h)]),     L(b) = (1 + log* b) log₂(2 + 2 log* b).

These are promises about one original input. The window answers
can be computed together before choosing the new layout. There is
no assumption about widths on the window minors. If those minors
are themselves hard and large, their cost can dominate the result.

## What the width counts

Adding a member of G cannot increase d, and removing a nonmember
cannot increase it either. Thus a minimiser is

    Z_i = A_{i−1} ∪ (G ∩ B_i).

Equivalently h_i is the rank gained by adding the early losers
A_{i−1} − G to G ∩ A_i. Zero means no early loser can replace a
winner strictly beyond block i in the basis G, regardless of price.
For a representation in basis G, h_i is the rank of the rectangle
of early loser columns on rows strictly beyond block i. This follows
by quotienting out the coordinates in G ∩ A_i. With no representation,
it is the maximum size of a simultaneous exchange replacing late
winners by early losers. Extend G ∩ A_i first with as many early losers
as possible, then complete from G. The reverse inequality follows
from independence.

For example, take one rank-one pair for each of k links across
each successive block boundary, in direct sum. Each pair has one
element on either side of its boundary and its right element wins.
Every internal boundary has deficit k, and all h_i are zero. Even
with many blocks no triple sees the whole problem. A test taking
the minimum only over the original prefix positions inside a block
can still see deficit k throughout the interior blocks if the
left endpoints of outgoing links come before the right endpoints
of incoming ones.

## Predicting the middle

Let P_i be the winners inside B_i of the ith window. Then

    |(G ∩ B_i) − P_i| ≤ h_{i−1},       |P_i − G| ≤ h_{i+1}.        (1)

Indeed contract Z_{i−1} in the full instance. Only global winners
can still win, and exactly d(Z_{i−1}) global winners **outside**
the contraction are lost by counting ranks. Every survivor inside
B_i wins in the window. The window contracts a subset and removes
some competitors, so the greedy predecessor test only gets easier.

Conversely restrict to Z_{i+1}. It retains every global winner
there and adds exactly d(Z_{i+1}) more. Every window winner in
B_i wins in this restriction, since we undo contractions and
remove some labels. Use the empty and full sets for missing cuts.

One can stop here and [repair](../repair/ROOT_REPAIR.md) the union
of forecasts if the summed widths are sufficiently small. This
route incurs at most 2 Σ h_i wrong bits. The next step can tolerate
a linear sum even with no advance information on the widths.

## Constructing a new layout

Make a list, using arbitrary order inside each appended set.
Use empty sets for out-of-range indices.

    for i = 1 through m+1
        append P_i
        append B_{i−1} − P_{i−1}

In particular the forecasts for two adjacent blocks appear before
the rejected labels of the first of those blocks. Every label occurs
once. The milestones before appending P_{i+1} are

    Y_i = A_{i−1} ∪ P_i,

with empty and full end milestones. By (1), d(Y_i) ≤ 3h. Start
from Z_i and pay one for each removed winner and each added loser.

Between Y_i and Y_{i+1} the first phase appends P_{i+1}. No prefix
raises the deficit by more than h, since at most that many losers
are added. Read the second phase backwards from Y_{i+1}. It removes
part of B_i − P_i, hence at most h winners. This proves depth at
most 4h for **every** prefix, even partway through either phase.
Run the [exact depth scan](DEPTH_SCAN.md), trying increasing budgets.
All its decisions use the original matroid. In particular a forecast
never forces the corresponding membership bit.

The same argument works given any forecasts with at most a false
positives and b false negatives per block. Depth is at most
h + a + b + max(a,b). This variant dispenses with window solves
if other information already gives such forecasts.

## Verification and limits

[Lean](../../LinearMatroid/BufferedLayout.lean) proves the contraction
count, both window bounds for arbitrary bracketing cuts, the change
of deficit under moving a cut and the final numerical bound. The
assembly of the layout, the simultaneous exchange interpretation
and the algorithmic comparison accounting are written proofs.
[Checks](../../scripts/check_buffered_layout.py) compare the formula
with subset enumeration on small blocks and use the recursive scan
with naive maxima on 7,344 binary cases, including 1,678 of positive
width. An adjacent-pair check has boundary deficit 40 and new depth
zero. The checks do not measure the batched comparison cost.

The original general question remains. We need a cheap way to
obtain suitable forecasts and blocks together. A single giant block
has width zero on every input and simply puts all the work into
one forecast. Conversely, making blocks tiny can make h large.
