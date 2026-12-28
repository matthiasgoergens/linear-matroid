# Finding the fewest low-depth pieces and paying for what crosses them

[Release ranges](RELEASE_RANGE.md) show why distance can grow
quadratically on a random minor and give a robust alternative.

For a layout of an arbitrary matroid, let dᵢ be the deficit of the
first i labels, their rank minus their number of winners in the true
minimum basis G. Put F = Σ dᵢ. Break price ties by label.

An interval [a,b) is evaluated after contracting the first a labels,
keeping only positions a through b−1. Its **depth** is the maximum
deficit computed in this interval minor using its own optimum.
Fix k. Let t be the smallest number of internal cuts (seams) needed
to partition the layout into pieces of depth at most k.

**Results.** Without knowing t, its locations or the deficits we can

* find a partition attaining t and solve every piece in expected
  O(13ᵏ n) comparisons,
* predict the full basis with at most √(t R) missed winners, where
  R is F minus the sum of the local deficit areas of those pieces,
* hence solve exactly in expected O(13ᵏ n + P(n) √(t R)) comparisons.

Here H(n) = 1 + log* n and P(n) = H(n) log₂³(2H(n)). We use the
written [general bound](../general/FLOOD.md) and [single-mask repair](../repair/REPAIR_FRONTIER.md)
for the last step. All unweighted work is free. The first two claims
only use the [depth scan](DEPTH_SCAN.md) and elementary matroid facts.

Another algorithm below gives **expected linear comparisons** for
fixed k, F = O(n) and t = O(n/H(n)^(1+ε)) for any fixed ε > 0.
The earlier [bad gap bound](GAP_MERGE.md) counted all gaps with
dᵢ > k. Here a whole region of such gaps may cost only one seam.

## Longest feasible prefixes

Depth at most k passes to every subinterval by
[interval monotonicity](LAYOUT_SLACK.md#why-errors-do-not-propagate-down-the-recursion).
Start a fresh depth scan on the remaining interval. Stop at the first
overflow. Immediately before that insertion we have the optimum on
the longest feasible prefix. Indeed the loads so far are exactly
the deficits in that restriction, and never decrease as we extend
the restriction. Drop the offending step, contract the chosen prefix
and **include the offending label again** at the next start. If the
scan reaches the end without overflow, take the whole remainder.

To pay only for what was consumed, try horizons 1,2,4,… capped at
the end, restarting until overflow or completion. If g labels are
taken, g ≥ 1 and the previous horizon, if any, was at most g.
Total sizes tried are at most 4g. Taking a longer feasible prefix
than in an optimal partition can only delete pieces and shorten
the first remaining piece, which stays feasible. Induction gives
the minimum number of pieces. We make no optimality claim for R
among ties.

## Exact distance accounting

The union B of the local answers is greedy in the order of pieces
with true price order inside each piece. In particular B is a basis.
Let eᵢ be the local deficit at gap i, zero at seams. Since B fills
each seam to rank,

    dᵢ − eᵢ = |B ∩ Aᵢ| − |G ∩ Aᵢ|,       Aᵢ = first i labels.

Use the [inversion matching](../exchanges/INVERSION_MATCH.md) between the piece
order and true order. Every pair x in B−G, y in G−B is reversed
between the two orders. Within one piece no reversal is possible.
Thus x is in a strictly earlier piece than y. The number of pairs
crossing each gap is exactly dᵢ−eᵢ. In particular **every such
matching has total layout length R**.

Assign each pair to one seam it crosses. If m pairs use a seam at
position i, their distinct left distances i−pos(x) are at least
1,…,m in increasing order. Their distinct right distances pos(y)−i
are at least 0,…,m−1. So they cost at least m² in total. Summing
and using Cauchy gives

    |B−G|² ≤ t Σ m² ≤ t R.

This works for every partition. The same argument can use just the
seams assigned positive load. Repair B with its 2|B−G| wrong bits.
Neither the matching nor its cost is an algorithm input.

The coefficient is sharp even for the minimum-piece rule at k = 0.
Take the rank-m uniform matroid on 2m labels with the second half
cheaper. The first m labels fill the rank, the next arrival gives
overflow and the remaining contracted problem has rank zero. There
is one seam, m misses and area m².

## A second use of the hidden partition

Choose a uniform offset grid of spacing s. On each cell run the
budget-k scan. On failure solve the cell using the general solver.
Every failed cell contains a seam of a fixed minimum partition
**strictly inside it**, since a subinterval of one piece cannot
fail. Failed cells therefore have total size at most st for every
offset. Their expected solve cost is O(st L(s)), where
L(s) = H(s) log₂²(2H(s)). Use fresh randomness in these solves.

The union of the exact cell answers misses at most the sum of dᵢ
over grid cuts, since every disagreement pair crosses a cut. This
has expectation at most F/s. One final repair gives

    O(13ᵏ n + st L(s) + P(n) F/s).

Take s = ⌈P(n)⌉. Then s L(s) = O_ε(H(n)^(1+ε)), proving the linear
regime stated above. No partition needs to be constructed for this
version. On a fixed input we can interleave the two algorithms and
stop at the first exact result.

## A distinction from counting high gaps

For N = 2^j take N panels of length 2N, each a uniform matroid of
rank N, in direct sum. Each panel splits into two depth-zero pieces
at its midpoint. On panel i = 1,…,N let q be one plus the exponent
of 2 dividing i. Make the first q positions lose and the last q
win, with all other memberships as in the layout basis. This is
realised by placing the chosen winners first in price order.

The deficit is q throughout the middle of the panel. Since Σ q ≤ 2N,
F ≤ 4N² = 2n. For every fixed k a positive fraction of all gaps
exceed k as N grows, yet t ≤ 2N−1 even at budget zero. No panel
description or direct sum hypothesis enters either algorithm.
This separates the sufficient conditions, not the best algorithms
on this particular example.

Bounded average alone does not imply small t. Concatenate copies
of the sharp uniform example at each m, with a positive but
geometrically decaying fraction of labels at each fixed m. For
each fixed k, every copy of size 2(k+1) needs an internal cut
by heredity. This permits linear area with linearly many seams.

[Lean](../../LinearMatroid/SeamRepair.lean) proves that canonical pairs
cross pieces and checks the one-seam and sum-of-squares estimates.
The algorithms and remaining arguments above are written proofs.
The [test](../../scripts/check_seam_repair.py) uses the recursive scan with naive
maxima, checks the segmentation against dynamic programming over all
intervals and compares the residual formula with direct greedy.
