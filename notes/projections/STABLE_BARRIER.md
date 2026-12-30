# Even one question about small stable batches can cost a sort

[One partition for every interleaving](../exchanges/STABLE_CELLS.md) splits overlapping temporary batches into independent minors and checks all proposed batches in expected linear additional comparisons.

Fix a tree B in a graphic matroid. Does **every edge** belong to
some [stable batch](../exchanges/STABLE_PIVOTS.md) of at most t
pivots? The batch can be different for each edge.

**Theorem.** This one bit can cost Ω(n log t) comparisons in
worst-case expectation for zero-error algorithms. The optimum can
be public, and two parallel rounds of reciprocal pivots suffice.
Thus the sorting cost in [small batch search](SMALL_STABLE.md)
can be necessary even if we only want to know whether its union
covers the ground set. This says nothing against linear optimisation.

## A path with leaves

Take m ≥ 2, t = m. The tree B has a path 0 through m, with edge
bᵢ from i to i+1, and 2m−1 leaves attached at vertex 0. Add the
following outsiders.

* A probe pᵢ parallel to each bᵢ.
* For m leaves, a data edge from that leaf to m.
* For the remaining m−1 leaves, a dummy edge from that leaf to j,
  one for each j from 1 through m−1.

There are n = 6m−2 edges. Each outsider is paired with its path
or leaf edge in B. Use strict prices, cheapest first, in this order

1. dummy outsiders,
2. the probes in index order interleaved arbitrarily with the data,
3. path rows,
4. leaf rows.

Fix all unspecified orders outside step 2. The outsiders are a
spanning tree, hence the known minimum tree.

Every leaf row has only its own outsider across its fundamental cut.
It is the dearest row in that outsider's cycle. So it can pivot
immediately. Contracting the outsider and deleting the row just
removes that leaf. A probe can pivot only with its path row. It is
reciprocal exactly when no cheaper remaining leaf outsider crosses
that row. Contracting the probe and deleting the row shortens the
path, preserving every remaining incidence and preference. No
off-diagonal pair can pivot since a leaf outsider prefers its own row.

Thus all leaf pairs can go first and all path pairs second. For
an individual probe we may instead remove just its cheaper crossing
leaves and then pivot it. Every such leaf is necessary. If kᵢ data
edges precede pᵢ, the smallest batch containing that pair has size

    1 + (m−1−i) + kᵢ = m + kᵢ − i.

Here the dummies crossing bᵢ are exactly those with j > i. Hence
the answer is yes precisely when kᵢ ≤ i for every i.

## Counting yes leaves

Consider the m! orders alternating probe, data, probe, data, and so
on. All answer yes. At a common comparison leaf of two such orders,
put each data edge in the earlier of its two slots, breaking ties by
label. Slot i follows probe i. This preserves every comparison along
the path since taking coordinatewise minima preserves common strict
inequalities. Before probe i we now see the union of both data
prefixes. Distinct permutations differ at some prefix, giving kᵢ > i.
That would be a no input at the same leaf.

Therefore the uniform average depth on these yes inputs is at least
log₂(m!) by the prefix code inequality. Fixing random coins and
averaging gives the Las Vegas result. With b disjoint copies and a
fixed order between copies we get (m!)^b distinct leaves, since a
local batch is available on its own and restricting a global batch
to a copy preserves legality. This gives Ω(n log t) for n = b(6t−2).
The [same prefix argument allowing errors](UNION_BARRIER.md#allowing-errors)
applies to predicting the union here, even with up to bm/4 erroneous
edge bits on every run. Just count one probe bit per path position.

## Where to allow slack

On this family a constant fraction of **extra batch capacity** changes
the cost to linear. For s ≥ 1 partition the data by rank into buckets
of size at most s using recursive median selection. Compare each probe
to bucket boundaries to get Lᵢ ≤ kᵢ ≤ Lᵢ+s, counting only complete
buckets below it. Include every leaf pair and exactly the path pairs
with Lᵢ ≤ i. The result contains the entire size-m union and lies
inside the size-(m+s) union. It is itself stable because all leaf
pairs are present. The cost per copy is O(m log(2+m/s)). This works
even when probes are supplied in unknown order.

More generally, on **any** graph of dependencies of height two with
known first-layer pivots, where each second-layer pivot requires
exactly its cheaper neighbours in the first layer, bucket all endpoint
prices used for these comparisons together. Count neighbours in
strictly earlier buckets for each test and allow s extra pivots.
There are at most s possible missing predecessors in the same bucket.
This gives O(n log(2+n/s)) comparisons with free structural work.
It leaves open how to control the effect of an uncertain comparison
when predecessors have predecessors of their own.

## Checks

[StableBarrier.lean](../../LinearMatroid/StableBarrier.lean) proves
the factorial leaf count and depth bound for the displayed slot test
on binary comparison trees. Keys must commute with pointwise minimum.
For the graph use constant keys or the data slot clipped at m−1
with a fixed label tie break encoded in low digits. Clipping leaves
every tested prefix unchanged. The graph reduction, averaging, direct
sums and slack algorithm are written proofs.
[The exhaustive check](../../scripts/check_stable_barrier.py) computes
both stability projections by Kruskal for all allowed interleavings
at m = 2 and 3.
