# Tolerating misplaced winners in overlapping blocks

[Shared donors](BLOCK_REPLAY.md) give exact optimisation with different overlapping cutoff families for winners and losers under arbitrary prior comparisons.

[A multiscale obstruction](BLOCK_OBSTRUCTION.md) shows why the same two endpoint requirements cannot witness a constant fraction of errors for arbitrary supplied clocks.

[One protected winner](BLOCK_GUARD.md) can expose many losers. Here
we charge different losers to **different** winners within each
block. The price is a locality condition on the comparisons. It
allows long chains and arbitrarily many comparisons between blocks.

Fix a partial comparison order P and blocks of labels, each label
in at most d blocks, d ≥ 1. In any extension of P choose a cutoff
in each block. Predict a winner if the label passes **all** incident
cutoffs, i.e. comes at or before each cutoff. Count the least Hamming
error relative to greedy, optimising the cutoffs separately on each
extension. Write e(η) for the maximum of this minimum over extensions
obtainable from the true order by advancing at most ηn labels.
Take 0 < η ≤ 1. At η = 1 this includes every extension.

## A concrete result

Put H = 1 + log* n and L = ceil(H log₂(2H)). Suppose

* there are g ≤ Cn/L blocks,
* a directed graph generating P becomes a union of weak components
  of size at most b after removing O(n/b) vertices, for each
  1 ≤ b ≤ L.

Then for fixed d,C,η and any ε > 0, expected linear comparisons on
each input suffice to predict a basis missing at most

    εn + 4d (4/η)^d e(η)

winners in expectation. With unrestricted extensions one can use
the smaller coefficient 4d(d+1). No cutoffs or error bound are
supplied. This is a prediction theorem. As in [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors),
a sufficiently small constant error fraction on each required minor
would give exact expected linear comparisons.

For instance the graph condition holds for any orientation of a
forest. Root each tree and process it from the leaves. When the
unremoved subtree connected to the current vertex exceeds b,
remove that vertex and charge its disjoint batch of more than b
vertices. Each surviving child component has size at most b.
A directed path can have unbounded height and its transitive closure
can be a clique. In contrast, [colouring unresolved comparisons](PACKET_DISAGREEMENT.md)
can require one colour per label within a remaining chain. A chain
itself is easy. The point here is that the *blocks* can mix many
unrelated chains and need not be disjoint.

## Making the proxy

Use true positions w and a public tie order extending P. Choose
b = floor(cL) with c a sufficiently small positive constant, using
the general solver for bounded L. Use linear multiselection in each
block to divide it into consecutive chunks of size at most
a = ceil(δL), for a small fixed δ. For a very large block, first
subdivide arbitrarily into pieces of size at most L. There are
at most (C+d)n/L pieces in total. All guards and assignments below
can use these pieces, since their cutoffs are restrictions of the
original ones. Within each piece only constantly many chunks are
needed.

Put a marker just **after** each nonfinal chunk maximum and give
that lower bound to the next chunk. Give each removed vertex its
exact true key as an additional marker. At y let t(y) be the
maximum marker in its closed P-downset, default zero. Thus t ≤ w,
t is monotone on P, and between earlier and later chunks of one
piece we have w(x) < t(y). The strict inequality matters. Markers
can be implemented by doubling positions and adding one for an
after-marker.

There are O(n/L) distinct markers. Obtain suppliers by shared
maxima, and predict greedy W at (t, ID) within εn/2 misses using
[grouped prediction](../general/GROUP_FUTURE.md), all in expected
linear comparisons. We analyse the exact W, never needed explicitly.

Partition the labels into cells given by the surviving components
and singleton removed vertices. The recent predecessors

    R(y) = {z ≤_P y : w(z) > t(y)}

use the reflexive order. They lie in at most one cell. Indeed any
path through a removed vertex propagates a marker at least as late
as w(z). This is why the vertex deletion is performed on the
generating graph, before taking its transitive closure.

## A more general finite bound

Allow any such proxy and any partition into cells of size ≤ b.
Suppose R(y) meets at most k cells for each y, with k ≥ 1.
Call these its required cells. The cells can even depend on the
hidden order. For p pieces and dk b ≤ ηn/4, we claim

    |W − G| ≤ p(a+kb) + 4d (4/η)^(dk) e(η),                   (1)

where G is true greedy. For unrestricted extensions the term after
the plus sign can always be replaced by 4d(dk+1)e(1), with no
condition on dk b. Taking k = 1 and choosing δ,c small enough
proves the concrete result. Rounding costs O(n/L), absorbed by
raising the bounded-L cutoff.

### Assign donors without collisions

In each piece scan the false winners W − G in actual order. Keep
a queue of previous false winners needing a donor. Each new y
serves any one queued x in an earlier chunk whose cell is outside
the required cells of y. Remove that x, then enqueue y whether or
not it served anyone. The queue has length at most a+kb. If nobody
can be served, all queued labels are in the current chunk (at most
a−1) or in the forbidden cells (at most kb). Otherwise the length
does not grow.

Discard a target if it was left unserved in any incident piece.
At most p(a+kb) are discarded. Keep all donor assignments, even
from discarded labels serving as donors. Every remaining target
has at most d donors and each donor serves at most d targets.

### One extension for many targets

Mark each cell independently with probability q = η/4. Restore
all labels of unmarked cells to their true positions, propagating
along P. In formulas use the order by (s, ID), where

    s(y) = max(t(y), max {w(z) : z ≤_P y in an unmarked cell}).

A target succeeds when its own cell is unmarked and all required
cells of all its donors are marked. These requirements are consistent
by construction. Its probability of success is at least
(1−q) q^(dk). Conditional on success, expected marked volume is
at most dk b + qn ≤ ηn/2, so with probability at least half the
order advances at most ηn labels. The latter fact uses t ≤ s ≤ w
and equality s = w on unmarked labels, as in the [single guard
argument](BLOCK_GUARD.md#protecting-the-winners).

In this **one** extension every successful target still loses since
all its true predecessors precede it. Every assigned donor to such
a target still wins since its timestamp stays fixed and all other
timestamps only increased. Moreover the target precedes that donor.
Choose optimal cutoffs now. Each successful target either passes
all cutoffs and is itself an error, or fails some cutoff and the
corresponding later donor fails it too. A losing label pays once
and a winning label at most d times. Thus successes on outcomes
within the volume limit number at most d e(η). Take expectations
to obtain (1). For unrestricted orders mark with probability
dk/(dk+1) and ignore volume. Then (1−q)q^(dk) ≥ 1/(4(dk+1)).

## Scope

This handles fluctuating exceptions, including one late winner
spoiling an entire block for the earlier exposure test. It leaves
open whether arbitrary partial orders admit an equally cheap proxy
with a bounded number of required cells and small queues. The
separator assumption alone does not imply low cutoff error.

[Lean](../../LinearMatroid/BlockCells.lean) checks preservation of
donor clocks, the common extension and cutoff charge, and the queue
arithmetic. The existence of the assignments, counting and comparison
bounds are written proofs. The [checker](../../scripts/check_block_cells.py)
enumerates all marks on small binary examples and minimises over
all cutoff choices on orders with successful targets.
