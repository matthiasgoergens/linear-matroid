# Sorting a separator splits the optimisation problem

[Two extreme orders](FREE_SHORE.md) handle an independent separator
with an m-key complement in expected O(m log₂(2+n/m) + m L(m))
comparisons, where L is the current ordinary comparison rate.

[Pretending the separator is sorted](../packets/VIRTUAL_SPLIT.md) gives
ordinary smaller problems with no new comparisons. Each discarded
label or hidden order exception costs at most one missed winner.

Let P be a partial order of known comparisons and G its
[possible-exchange graph](SWAP_COMPONENTS.md) on a matroid. Use
strict priorities with public ties. All graph operations, including
recomputing G, are free. Count additional weight comparisons.

**Separator lemma.** Remove any set S of labels from G on paper.
Let the remaining components have vertex sets A₁,…,Aₖ. Learn the
directions of just the edges **internal to S**. Recompute G using
these new comparisons. Every nontrivial new component lies in one
Aᵢ enlarged by some members of S. No member of S is needed by two
different parts.

There is no charge for the edges from S to its complement. These
could be the very edges connecting all the pieces. The algorithm
never deletes a separator label from the matroid merely because
it was chosen for S.

## Proof

A pair is an edge if a legal adjacent swap can change greedy.
Adding comparisons can only remove edges. Write G' for the new graph.
The surviving neighbours of each s in S all lie outside S. If
nonempty they induce a connected graph by [the link theorem](SWAP_LINK.md).
Consequently they all lie in a single Aᵢ. Attach s there, ignoring
isolated vertices. No surviving edge crosses the enlarged parts.
This proves the lemma. The reasoning works inside one current
component at a time, keeping the original matroid and updating P.

Equivalently, once the directions inside S are known, each pair of
core vertices that can communicate through S already has a path
outside S. This statement concerns components. It does not say that
the two core vertices are adjacent.

## A deterministic linear criterion

Suppose every induced subgraph on m vertices of the initial G, above
some fixed size, has a separator S of size at most m/12 leaving
components of size at most 2m/3. Let e(S) count internal edges. On
that subgraph require

    min(e(S), |S| log₂(2+|S|)) ≤ m f(⌊log₂ m⌋),

where f is nonnegative with finite sum over positive integers.
Then **deterministic O(n) comparisons suffice for exact optimisation**.
In particular this holds with balanced separators of size

    O(m / log₂^(2+ε) m)

for any fixed ε > 0. The constants may depend on the cutoff, the
separator bound and ε. An independent separator costs zero.

Indeed solve each current component recursively. Its edges are a
subset of those of the corresponding original induced graph, so
the same separator works. Query its internal edges directly or sort
the separator by merge sort, whichever gives the smaller budget.
The lemma gives child sizes at most 3m/4 even if the entire separator
reattaches in one place. Each label visits at most three nodes per
dyadic size scale since (3/4)³ < 1/2. Charging each visit O(f(j))
at scale j proves the bound. Finish bounded components by comparing
every remaining edge. With no edges left every extension gives the
same optimum.

More generally the proof gives O(n(1 + Σ_{j≤log₂ n} f(j))).
For instance the exponent 2 instead of 2+ε gives O(n log log(4+n)).
It suffices to have the separators in the graphs actually reached.

The exponent in this sufficient condition is an accounting result.
No lower bound on other algorithms is implied. At an empty transcript
a connected matroid has a complete possible-exchange graph, so the
interesting application is **after preparation**.

**Qualification on hereditary size bounds.** If the separator size
itself has a summable relative bound on *all induced subgraphs*, the
graph already has O(n) edges. In that case querying all edges suffices.
Indeed group the components off S into two sides each of size at most
2m/3. Use a component of size at least m/3 on its own if present,
otherwise accumulate components to m/3. Recurse on each side with
S added back to **both**. This covers all edges. Child sizes sum
to m+|S|, with each at most 3m/4. Along every path the product of
the factors 1+|S|/m is bounded by the exponential of the sum of
the relative bounds, counting each dyadic scale at most three times.
Distribute unit mass to children proportionally to their sizes.
Each leaf then has mass at least its size divided by O(n), proving
linear total leaf size. Bounded leaves have linear total edge count.
The distinction matters when using actual comparison costs instead
of sizes, or requiring separators only in graphs reached after
learning directions.

## One split with unequal parts

Let C(d) denote the worst optimal comparison rate per label on
arbitrary matroids of size at most d, in the deterministic or
worst-input expected setting. Write aᵢ = |Aᵢ|. Sorting a single
separator gives the following bound even without any recursive
separator property.

    O(|S| log₂(2+|S|) + Σᵢ aᵢ C(2aᵢ)).                       (1)

Use the [component rank construction](SWAP_COMPONENTS.md#turning-a-component-into-a-matroid)
on each enlarged part. Within it the attached labels are a known
chain. Scan the chain once with the core contracted and once with
the core deleted. By diminishing returns the first chain winners
always win, and the second chain losers always lose. The difference
in chain win counts is at most aᵢ by rank conservation on the two
full scans. Thus at most aᵢ chain labels remain undecided, without
a single comparison with a core label. Contract and delete the
certified bits in the part and solve the remaining minor of size
at most 2aᵢ. This is the initial [chain sandwich](../entropy/CHAIN_SANDWICH.md).
Isolated separator vertices need no comparisons.

Here is an alternative if sorting S costs too much. Let bᵢ be the
number of attached labels after learning only the internal edge
directions. Besides the cost of that learning we can pay

    O(Σᵢ min((aᵢ+bᵢ) C(aᵢ+bᵢ), aᵢ log₂(2+aᵢ) + aᵢ)).

For the second option sort Aᵢ. The remaining graph is bipartite
and thus a matching by link connectivity. At most aᵢ final pair
comparisons suffice. The first option solves the entire part.
For example, in expectation when every aᵢ ≤ d the additional cost
is O(n L(d)), where L(d) = (1+log* d) log₂²(2+2 log* d).
Use the [general rate](../general/PORTAL_FLOOD.md) for bᵢ ≤ aᵢ² and the
second option otherwise. By [graph entropy](../entropy/STAR_ENTROPY.md)
the internal directions themselves cost expected O(|S| + log₂ N)
if they have N possible orientations under P.

## Target triples instead of separators

There is a finer test that need not identify any separator. Call
{x,y,z} a **switch** if after some ideal of P all three are available
and restricting to the three after contracting the ideal gives
U₁,₃ or U₂,₃. Equivalently x starts live, dies after adding both
others, and has the same live bit after either one alone. In the
first case both kill x individually, so both are parallel to it.
In the other case the three form a circuit. Each pair in a switch
is a possible edge, using the ideal itself or adding the third
element. All three use the same starting ideal.

Choose any graph F of comparisons. Before seeing the replies, erase
its edges from G and discard all switches containing an erased edge.
Form clusters of remaining edges by identifying all three edges of
each surviving switch and taking transitive closure. A lone edge
gets its own cluster. Clusters may share vertices.

**After querying F, every nontrivial surviving component uses edges
of just one cluster.** In particular if F hits every switch, the
final graph is a matching. A linear number of queried pairs hitting all switches suffices for a
deterministic linear finish. More generally a uniform bound d on
the number of distinct endpoints per cluster gives a finish in
n C(d) comparisons by component decomposition. No charge is made
for the number of clusters sharing a vertex.

To prove this, colour edges by cluster. Every new switch was an
old switch and none of its edges were queried. At a vertex x,
the [link proof](SWAP_LINK.md#following-one-rank-increment)
needs colour agreement only when swapping two adjacent additions
changes the step that kills x. Precisely then the three labels
witness a switch. Hence all surviving edges at x have the same
colour. Follow paths to conclude. This also works with a certified
superset of the switches, for example all graph triangles.

One can even choose a different pair of chains for each switch.
Take any list of pairs of known chains, with total length O(n)
counting repetitions. Suppose every switch contains a pair with
one endpoint on each chain of some listed pair. Merge each pair
of chains by ordinary linear merge. This orders every requested
pair, which suffices since the argument only uses comparability
after the queries. Finish the matching in one round.

For example let the labels be three known chains of length k.
Merging just two and finishing the matching costs at most 3k−1
comparisons. Indeed every switch needs one label from each chain,
and each remaining edge touches the third chain. In the uniform
rank-k matroid, positions i and j in different chains are possible
partners whenever i+j ≤ k+1. Put i−1 and j−1 predecessors first
along with k+1−i−j members of the third chain. Thus the initial
graph can have quadratic size even though the last round is small.

## Verification

[SwapLink.lean](../../LinearMatroid/SwapLink.lean) now proves the stronger
local connectivity implication using only single-ideal switches.
[SwapShore.lean](../../LinearMatroid/SwapShore.lean) proves monotonicity,
the attachment and disjointness statements, closure of cluster
supports, and the rank and scale arithmetic. The recursive algorithm,
rate estimates and use of the component solvers are written proofs.
