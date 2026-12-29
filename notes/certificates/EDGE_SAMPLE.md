# Finding a sparse remainder behind hidden vertices

Suppose a public graph proposes comparisons on n keys. Let H consist
of the wrong proposals on the actual strict order. For any hidden
vertex set S put s = |S| and W = |E(H−S)|. There is a way to delete
few vertices and **learn the entire remaining error graph**, with
no additive εn in the deletion count. This is useful when s/n tends
to zero. Compare [sparse deletion](SPARSE_DELETION.md), which has a
better approximation factor at fixed accuracy.

## A sampling identity

Sample proposals independently at rate 0 < p < 1. In a uniform
random scan keep each vertex unless it has an earlier kept neighbour
in the sampled error graph. Let C be the rejected vertices, U the
number rejected with **exactly one** earlier kept sampled neighbour,
and R the number of unsampled errors between kept vertices. Then

    p E R = (1−p) E U,                       (1)
    E U ≤ E |C| ≤ 2s + 2pW.                 (2)

In fact (1) holds for each fixed scan order. Orient an error i from
the earlier endpoint x to the later endpoint y. Hide its sampling
coin. All decisions before y are independent of this coin. Call i
ready if x was kept and no other sampled error joins y to an earlier
kept vertex. With the coin off a ready edge contributes to R. With
it on the edge contributes to U. These describe all contributions
exactly, since only a unique earlier neighbour can earn the latter
charge. Sum the two expectations over the same ready events.

For (2), conditional on the sample the [random scan](PIVOT_COVER.md)
has expected cover size at most twice optimum. S plus one endpoint
per sampled error outside S is feasible. Take expectations. S can
depend on the full true order but must precede the sampling.

The scan needs expected O(n) comparisons even with dense proposals.
We never ask it to name blockers or compute U. On the kept vertices
apply [graph correction](../batches/BUCKET_GRAPH.md) with fresh coins,
using the original proposals. All remaining errors are unsampled.
By (1), (2) and concavity the total expected comparisons are

    O(n log₂(2 + (W + s/p)/n)).

These are simultaneous performance bounds against every S. The
algorithm sees only the proposal graph, keys via comparisons and p.

For example, if W ≤ C₀ n and s ≤ n/D for some known D ≥ 2,
take p = 1/D. We learn H−C in expected linear comparisons and
E|C| ≤ 2(1+C₀)n/D. The graph incident to S could have Θ(n²/D)
edges. If H−S belongs to any decidable family closed under vertex
deletion, search the learned graph for a smallest further deletion
to that family. It costs at most s more vertices since S−C works.
This search can be exponential. We do not recover S itself.

## A single input with no partitions supplied

Start with a basis B, charging separately to find it. Propose that
b precedes x for every b in B, x outside with B−b+x a basis.
Thus H is the improving exchange graph. Put

    h = 1 + log* n,   L = ceil(h log₂(2h)),   D = L (1 + ceil(log₂ L)).

Treat n ≤ 2 directly. Suppose after deleting at most n/D hidden
vertices the graph has O(n) edges and satisfies the following
fragmentation condition. At each i ≥ 0 one can delete at most
K n 2^(−αi) more vertices so every component has size at most
2^(2^(2^i)), for fixed K and α > 2. The extra deletions can be
different at each scale. Only the original instance needs this
property. **Exact optimisation takes expected O(n) comparisons.**

Use the preceding algorithm and search for a smallest further
deletion restoring the fragmentation condition, using the original
n throughout. It is hereditary with that normalisation. Stop testing
once one block suffices. Let Z be the union of both deletions.
Force Z to agree with B and solve the remaining release. The
fundamental exchange graph of this release at B−Z is precisely
the original graph restricted to surviving labels, by lifting a
single exchange. At each scale take components after the extra
deletions as blocks and put deleted vertices into singleton blocks.

For each union of blocks every crossing improving edge meets the
extra deletion. The two [extremal releases](../layouts/RELEASE_RANGE.md)
count gains in opposite directions. In each, pair gained outsiders
with lost rows by an [improving matching](../exchanges/IMPROVING_CUTS.md).
The directions use disjoint endpoint sets, so their sum is bounded
by the extra deletion size. These bounds use original n. If |Z| ≤ n/2
replace K by 2K and apply [fresh training](../layouts/FRESH_BLOCKS.md)
to the remaining release. Lift the result. Forcing |Z| bits changes
at most 2|Z| bits including spill by [batch forcing](../prediction/BATCH_SPILL.md).
If |Z| > n/2 simply predict B, also within 2|Z| bits.

The expected error is O(n/D). Apply [single prediction repair](../repair/REPAIR_FRONTIER.md)
with the [general terminal rate](../general/FUTURE_TREES.md) O(L).
The repair bill is O(n) in expectation. No favourable properties
of the subsequent repair minors are assumed.

## A concrete decision test

Here is a simpler target if we can repeat preparation on every
minor. Fix δ = 1/1024. The general Las Vegas linear comparison
bound is equivalent to this assertion for some **fixed** integer b.

* On every matroid and order, produce a basis B in expected O(n)
  comparisons with probability at least 1/2 of the following property.
  Deleting δn vertices from H suffices to leave components of size
  at most b. Only B is returned. Round the allowance down.

Necessity follows by taking the optimum. For sufficiency, on a good
trial W ≤ bn/2. Use p = δ/b so E|C| ≤ 3δn. With probability at
least 1/2 conditional on a good B, |C| ≤ 6δn. After graph correction
we can check for a further deletion of size at most δn by free search.
To control costs on bad trials, cap the scan plus correction at a
large constant times n, chosen so timeout on good trials has
probability at most 1/4. Retry from scratch on timeout, oversize
cover or failed check. Success probability is at least 1/8 per trial.
A successful check is valid even on a bad trial.

Force at most 7δn vertices and solve the remaining components by
[exact splitting](../exchanges/IMPROVING_CUTS.md) and sorting inside
each. This costs O(n log(2b)) and gives at most 14δn wrong bits.
Use [fresh prediction repair](../repair/SQUARE_REPAIR.md) on every
minor. This proves sufficiency. The fixed-scale conclusion also
follows from the older fixed-accuracy sparse deletion theorem.

The open step is producing B. The criterion allows every membership
bit of B to be wrong, as on disjoint pairs with the expensive member
chosen from each. It can be demanding on easy instances too. In a
balanced uniform matroid with all outsiders cheaper than all rows,
H is complete bipartite and this particular B fails for large n.
Failure of one choice of B gives no general lower bound.

[Lean](../../LinearMatroid/EdgeSample.lean) proves prefix invariance,
the residual and unique-victim charges and the independent-coin
identity for the greedy scan rule. The comparison algorithms,
random-order bound and matroid applications here are written proofs.
