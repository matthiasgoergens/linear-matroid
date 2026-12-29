# Finding a small set of exceptions to a matroid split

[Simultaneous cover extensions](SPARSE_COVER.md) preserve every cover
up to a relative increase in size, with linear expected comparisons
when the hidden matching size is O(n/log n).

[Prescribed greedy matching](ORDERED_MATCHING.md) recovers disjoint
exchanges in any public priority order. Decreasing prices give a
factor-two approximation at every cardinality budget. The required
order can itself encode sorting.

If only the exceptions are needed, [random greedy covers](PIVOT_COVER.md)
give expected size at most 2k in expected linear comparisons for all k.
The matching below gives a pointwise size guarantee.

[Stable transversal leaves](STABLE_MATCHING.md) improve the logarithmic
factor below to a double logarithm.

Choose any reference basis B and partition the labels into blocks.
Orient weights cheap first, with ties broken by label. An offending
pair is a row b in B and an outsider x in a different block with
x cheaper than b and B−b+x a basis. Write k for the maximum number
of disjoint offending pairs.

**Theorem.** In expected O(n + k log(2+k)) comparisons on each order
we can find a maximal matching of offending pairs. Its endpoints
give an explicit cover of size at most 2k. The algorithm does not
need k. In particular k = O(n/log n) suffices for linear cost even
if there are quadratically many possible comparisons.

Contract the covered rows and delete the covered outsiders. In this
forced problem no improving exchange at the induced reference basis
crosses the partition. Indeed, feasibility at this basis is exactly
the original exchange test with the removed endpoints excluded.
By [one-sided lifting](../exchanges/IMPROVING_CUTS.md#one-direction-is-enough-to-certify-a-block)
the forced optimum is obtained by solving the blocks independently,
contracting the remaining reference rows outside each block. This
works simultaneously for **every further fixing agreeing with B**.
In particular a solver can choose more such fixings after seeing the
cover. Lifting the forced optimum misses at most the cover size in
the original problem, by the forced-change argument in the same note.

This finds actual labels to set aside. The earlier prediction bound
of k misses for the unforced block union needs no cover and can be
sharper. The covered labels are provisional decisions. They need
not be mistakes and the other labels need not retain their decisions
when the cover is released. For example, in a rank-one pair with
the wrong reference member, forcing just the reference member already
removes every improving edge but changes the outsider's membership.
A linear number of disjoint violations can still cost O(n log n).

## General comparison problem

The same algorithm applies to **any** known bipartite graph whose
edges are active exactly when their row key exceeds their column
key. Exchanging sides reverses the inequality. The sole batch
primitive asks which rows have any active edge to the current
columns. Compute each row's minimum eligible column key and compare
it to the row. With the inequality reversed use maxima. This costs
expected O(r+c) comparisons for r rows and c columns by
[set extrema](../../THEORY.md#verification-and-sampling).

Run h rounds, each consisting of a row split then a column split
in each child. Take h = ceil(log₂ n) for n ≥ 2 total vertices.

1. Sample each row independently with probability 1/4. Recursively
   match these rows against all columns.
2. Discard the sampled rows and matched columns. Use one batch to
   keep just the remaining rows with some active edge to a free
   column. Call them pending.
3. Recursively match pending rows against the free columns. Unite
   the two matchings.

Use fresh masks at each recursion node. Stop on an empty side. At
depth 2h sort the remaining keys and scan the active edges greedily
in a fixed public edge order. The result is maximal since removed
unmatched rows cannot meet a surviving free column.

## Why the pilot can pay for pending rows

Imagine drawing masks at every node of the full binary recursion
tree on the original vertex sets, including vertices never needed.
Each edge has a path determined by the sample bits of its two ends.
Sort edges lexicographically by path, sampled branch first, breaking
ties by the public edge order. For each fixed tape the algorithm
implements the ordinary greedy matching in this order. A removed
edge is either inactive or blocked by an earlier match. In particular
the order **within the first child**, extended to all edges, is
independent of the parent's sample. This is why we use a fixed depth.

Fix that child order and all row coins except i's. If i would be
pending when absent, it must be matched in the pilot when present.
Otherwise inserting its edges changes no accepted edge in the greedy
scan, leaving an active edge between two unmatched vertices. Thus

    E pending ≤ 3 E pilot matches.

The factor three is the odds against inclusion. Nothing assumes
independence between the returned matching and the sampled rows.

## Two splits at a time

Write m for the number of matches ultimately returned from a node,
and a for the number returned by its first child. After the row split
the sum R of child row counts satisfies

    E R ≤ r/4 + 3 E a.

The column splits copy those rows at most twice. Their output column
counts sum to C with E C ≤ 2c/4 + 3 E m, since the two column pilots
return disjoint subsets of the final matching. The grandchildren
therefore have total expected size at most

    E(2R + C) ≤ (r+c)/2 + 9 E m.

At any given depth **all returned matches are disjoint**. Thus for
total expected size S_j after j rounds, S_{j+1} ≤ S_j/2 + 9k.
Each round costs O(S_j) in expectation including both column batches.
Summing gives O(n + kh). Sorting the leaves costs O((1+k) log n)
since S_h ≤ 1 + 18k. Finally k log n ≤ k log k + O(n) for k positive.

## Checks

[Lean](../../LinearMatroid/MatchingPilot.lean) proves greedy coverage,
stability on inserting an unmatched row, the biased sampling bound
per row and the two-split arithmetic. The recursion coupling, cost
summation and application to matroids are written arguments.
Run `python3 -B scripts/check_matching_pilot.py` for finite sampling checks
and a comparison against the global edge order. The harness scans
the active graph directly in place of the set-extrema algorithm.
