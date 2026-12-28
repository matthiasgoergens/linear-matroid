# Find the last rival outside the public graph

[Shared representatives](../trees/SHARED_REPS.md) give exact expected
O(n log₂(2+kK)) comparisons for fractional exchange-edge covers
of width k and total weighted tree size Kn. This removes both the
log of log-star and the need for a per-label load bound.

Suppose different local trees help with different exchanges. Even a
single outsider may need an unbounded number of them. Sampling trees
to cover every neighbour can cost a factor log n. We can reduce this
to **log of log-star** at constant load and width.

## The edge hypothesis

Fix a finite family of public binary trees on subsets of the n labels
with nonnegative weights. Each label occurs with total weight ≤ K,
where K ≥ 1. For every basis G, choose on each tree a subgraph of
the fundamental exchange graph at G on its leaves. Across each
directed edge cut of the tree require triangular length ≤ k, k ≥ 1.
That is, any k+1 requests xᵢ → yᵢ in the same direction across the
cut include a backwards edge xⱼ → yᵢ for some j > i. Every exchange
at G must be included with total weight at least one.

Only the trees and weights are fixed in advance. The subgraphs can
depend on the basis. This drops the bundle count from
[approximate circuit ranks](../trees/NEAR_CIRCUITS.md#splitting-a-column-across-trees).

**Theorem.** With H = 1 + log* n the exact minimum basis takes

    O(n log₂(2 + k K H))

expected comparisons on each input. Unweighted computation is free.
For bounded bundles use the earlier linear result instead.

## A graph of local rivals

Fix a strict cheap-first order with public tie breaks. Take

    B = ⌈H log₂²(2H)⌉,       t = ⌈8192 k K B⌉.

On each tree with m leaves, cut off residual subtrees bottom up
as soon as they contain at least t leaves. There are at most m/t
cuts and the remaining components give blocks of size < 2t.
A block may have several boundary edges.

Build a public graph D joining labels that occur in the **same block**
with total weight at least 1/2. Its degree is at most 4Kt, since
each tree through a given label offers fewer than 2t neighbours.
Learn all directions of D. Also sample each tree independently with
probability min(1,32w) for weight w and learn all directions inside
each of its blocks. Call the combined order P.

The union has expected O(nKt) edges. Use [graph learning](../entropy/STAR_ENTROPY.md)
with the uniform distribution on acyclic orientations. An orientation
is determined by its indegrees since a nonempty balanced difference
would contain a directed cycle. Thus for e edges the cost is
O(n log₂(2+e/n)) in expectation. Jensen gives the theorem's rate.
One should not charge for explicitly comparing every edge here.

## Charge just one request per target

For analysis take the true optimum G. All its exchange arcs point
forward. For each outsider y with an incoming exchange outside D,
choose **the most expensive such neighbour** x(y). This choice is
fixed before tree sampling. At least 1/2 weight includes this arc
with endpoints in different blocks.

In a tree including this external request call it thin if fewer
than B labels of y's block lie strictly between x(y) and y.
Assign it to the first oriented cut edge from y's block toward x(y).
All requests assigned there come from one target block. Sort the thin
targets by increasing weight and take every B-th, starting at the first.
If a later selected source were adjacent in the chosen subgraph to
an earlier selected target, that source would be cheaper than the
earlier target. The earlier target and the intervening B−1 or more
thin targets would all lie strictly between this later source and
its own target. This contradicts thinness.

Thus the subsequence is triangular, even if sources in the full list
repeat. There are at most kB thin targets per oriented cut, costing
over all trees at most

    Σ_T w(T) · 2kB |T|/t ≤ 2kBKn/t ≤ n/4096

in total thin weight. At most n/1024 targets have thin weight above
1/4. Each other target needing a witness has at least 1/4 weight
of good trees. The chance of sampling none is at most exp(−8).

For a successful target, every incoming exchange is already certified
in D or has at least B known predecessors of y strictly after its
source in the true order. They need not be exchange neighbours.
The algorithm never had to identify x(y). Choosing it *outside D*
avoids a problem with the latest neighbour overall, which may be
local while concealing an earlier, unresolved nonlocal rival.

## Finish with a smaller comparison problem

The [true-window reduction](../boundaries/TRUE_WINDOW.md#how-to-use-this-in-a-comparison-algorithm)
now applies. Concretely, sample min(n,⌈8n/B⌉) labels uniformly and
give each label its latest sampled weak P-predecessor as key, using
a common bottom sentinel and a public extension of P to break ties.
Keys are found by batched set maxima. The key order respects P.
Except with probability exp(−8) per successful target, some sampled
predecessor separates it from all its non-D neighbours at once.
Every such target loses in the proxy order by its fundamental circuit.
Targets without a non-D neighbour always lose if outside G.

Hence the proxy basis misses at most n(1/1024 + 2 exp(−8)) winners
in expectation. [Grouped prediction](../general/KEY_FLOOD.md#apply-to-sampled-predecessors)
on O(n/B) keys introduces at most n/200 further expected wrong bits
in O(n) expected comparisons. Bounded small sizes can be sorted.
This meets the n/96 prediction threshold.

The hypothesis passes to minors by lifting bases and restricting
chosen graphs to surviving endpoints, as in [the bundle proof](../trees/NEAR_CIRCUITS.md).
For a dual minor predict in the reverse order on the corresponding
primal minor and complement. [Fresh repair](../repair/PREDICT.md) gives the
claimed exact bound by the same geometric sum since the rate is
nondecreasing.

Only learning D needs the growing logarithm when k and K are fixed.
Indeed for the sampled blocks include only comparisons against sampled
keys inside each block, using the same sample as for the proxy.
This costs O(nKt/B) expected comparisons by direct scanning. Use
the actual comparison closure as P. Although it now depends on the
sample, the B intervening labels are fixed conditional on the tree
draw and each sampled one still becomes a predecessor. Thus the same
proof works. This isolates a possible route to a linear bound.

[Hidden shifts](RIVAL_SHIFTS.md) limit the public tree hypothesis.
[Lean](../../LinearMatroid/RivalBlocks.lean) checks the thinning argument
and the local weight inequality. The graph construction, averaging
and algorithmic reduction are written proofs.
