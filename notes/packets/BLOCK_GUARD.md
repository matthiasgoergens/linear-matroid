# One nearby order witnesses the errors of overlapping blocks

[Shared donors](BLOCK_REPLAY.md) give exact optimisation with different overlapping cutoff families for winners and losers under arbitrary prior comparisons.

[Distinct donors](BLOCK_CELLS.md) tolerate Hamming errors on overlapping blocks under an additional locality condition on P.

[Restoring one key](BLOCK_RESTORE.md) pays for exposed losers on
a sequence of progressively thinned samples. We can instead charge
a **single order** obtained by advancing arbitrarily few labels of
the actual input. This gives a constant coefficient even for a
partial order of unbounded height. The order is chosen in the proof.
It need not have the distribution of any sampled order.

Minimise on an arbitrary n-element matroid. Let P be the transitive
closure of known comparisons. Supply g blocks with m incidences,
possibly overlapping. Fix these data before sampling. In an extension
of P call a loser **exposed** if every block containing it contains
a later winner. This includes losers in no block. Write X(k) for
the largest number exposed in any extension obtained from the true
order by advancing at most k labels. That is, decrease at most k
positions as real priorities, preserving all other priorities.

Put H = 1 + log* n and L = ceil(H log₂(2H)). If m ≤ dn and
g ≤ Cn/L for constants d,C, then for any fixed ε,η > 0 there is a
rank-sized prediction with expected misses on each input at most

    εn + X(floor(ηn)),

using expected O_{d,C,ε,η}(n) additional weight comparisons.
We need neither X nor a witness order. The exposure test uses the
**original** blocks, even when the algorithm subdivides them.

For example a linear preparation on every required minor giving
expected X(floor(ηn)) ≤ n/50 for some fixed η > 0 would suffice
with ε = 1/100 by [fresh square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
We have no universal construction. The exposure requirement is
one-sided and stronger than being close in Hamming distance to
a prefix in every block. A single late winner can expose many losers.

## The sample and a finite bound

Subdivide the blocks arbitrarily into b pieces. Let w be the
positive true positions and use a fixed ID order extending P.
Sample each label independently with probability 1/D. For y take
its own label and the true prefixes through y in all its pieces.
Union these pools over its closed P-downset. Let t(y) be the latest
sampled position in the resulting pool, or zero. Thus t ≤ w and
t is nondecreasing along P. Write W for greedy by (t, ID), G for
the actual optimum.

For every integer l ≥ 1,

    E |W − G| ≤ X(b(l−1)) + b(l−1) + b l + (m+n) exp(−l/D).     (1)

The key is to choose the last **eligible** winner per piece.
Choosing the last winner and only then checking its eligibility
would bias the tail bound.

## Protecting the winners

Call y good if fewer than l members of its closed P-downset
have true positions strictly above t(y). For any fixed y, failure
requires missing all of the last l members of that downset. Hence
the expected number of bad labels is at most n exp(−l/D).

In each piece with a good W winner, choose one such winner y
maximising t(y). For each chosen y protect its timestamp by
setting aside those downset members with w above t(y). The union
R costs at most b(l−1) labels, regardless of how the winners were
chosen. Restore every other label and propagate along P, setting

    s(z) = max(t(z), max {w(x) : x outside R, x ≤_P z}),

with reflexive comparison and empty maximum zero. We have t ≤ s ≤ w,
s equals w outside R, and s(y) = t(y) for every protected winner.
Sorting by (s, ID) extends P. Only R needs to move earlier. At a
tie place the moved labels just before or after the unique unmoved
label there according to ID, using sufficiently small perturbations.

Each protected winner still wins because its predecessor set can
only shrink relative to the proxy. Every true loser outside R still
loses because all its true predecessors still precede it. These two
claims use diminishing returns in the **same** order.

Consider a good x in W − G outside R. If every incident piece
contains a good W winner with timestamp strictly above w(x), the
chosen winner there still witnesses exposure of x. Thus the original
blocks expose x too. Charge all such x together to X(b(l−1)).

## The final stretch

In each remaining witnessing piece count all good W winners x
such that no good W winner there has timestamp above w(x). From
the earliest counted x to the last counted y there is no sampled
piece member in (w(x),w(y)]. Otherwise its position would raise
t(y) above w(x). Charge the last l piece positions through y
directly. Each other counted position starts an empty window of
l following piece members. Count all possible empty windows before
choosing winners. Their expected total over pieces is at most
m exp(−l/D). This proves (1), including pieces with no good winner.

## Paying for the prediction

Choose l = aD for a large fixed integer a. Take D = floor(cL) for
small fixed c and pieces of size at most AD for a large fixed
integer A. Then b ≤ g + m/(AD), so bl ≤ (aCc + ad/A)n. Choose
parameters so bl ≤ min(η,ε/8)n and (1+d)exp(−a) ≤ ε/4.
For bounded L where D < 2 use the general solver directly.

Compare sampled members within their pieces, paying at most Am
comparisons in expectation. Propagation of pool sets is free.
[Shared maxima](../../THEORY.md#verification-and-sampling) identify
all suppliers in expected linear comparisons. The zero group can
be processed first in public order. With u positive suppliers,
[grouped prediction](../general/GROUP_FUTURE.md) approximates W
to εn/2 misses at expected cost O_ε(u H log₂(2Hn/u)), zero if u
is zero. Average by concavity using E u ≤ n/D. The result is linear.
Combine with (1) by the triangle inequality.

[Lean](../../LinearMatroid/BlockGuard.lean) proves the simultaneous
splice, preservation of clocks and the empty-window implication.
The counting, probability and comparison bounds are written proofs.
The [checker](../../scripts/check_block_restore.py) tests all samples
at three strides on seeded small binary matroids.
