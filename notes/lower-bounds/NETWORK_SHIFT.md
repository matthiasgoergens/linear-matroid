# How many wires does a hidden translation need?

The [public network criterion](../ideals/RUN_NETWORK.md) cannot
give linear comparisons on all matroids with a fixed network of
linear size, **even allowing arbitrary depth**. There is a sharp
trade-off on the [hidden translation orders](../adaptive-tests/SHIFT_PAIRS.md#a-hidden-translation).
Put r = 3^k, k ≥ 1, and n = 12r. On this promise the minimum
wire count with depth at most h ≥ 2 is

    Θ(n h (r^(1/h) − 1)).

This is Θ(n log n) once h ≥ log₂ n. Also every backward search
with at most n/12 public stopping hubs needs Ω(n²) records on
the full instance. This rules out the more permissive stopping
test irrespective of the size of the graph. Even the
[public comparison graph test](../ideals/RUN_BATCH.md#a-general-test-with-a-public-graph)
itself needs Ω(n²) edges here.

These are structural bounds. On the promise a first batch of
O(log n) comparisons suffices to choose a linear-size network of
depth two. Exact optimisation on this support takes linear comparisons.

## The demands

Recall the binary matroid with two public bases in the translation
construction. Mates and early selectors win, late selectors lose.
Contracting the early winners and deleting late selectors leaves
2r independent parallel pairs

    L(i,c), R(i+d,c)       for i in (ℤ/3)^k and c in {1,t}.

Their endpoints are consecutive in the price order. The shift d
is common. Put the left label first in each pair for the lower
bounds. The early winners and one target per pair already fill
the rank. Hence these are genuine feasible exchanges in the
original basis, and the only target-to-target exchanges. Distinct
shifts demand distinct destinations at every left input.

Pick any active path for each demanded pair. **All 2r paths are
vertex-disjoint within one order.** If two met, splice the prefix
of the later pair to the suffix of the earlier. This gives an active
path from a dearer input to a cheaper output, violating soundness.

Consequently at most r paths can meet r stopping hubs. For each
other path the backward search must record the actual input at the
output. Summing over the r shifts forces at least r² distinct
records. Likewise in the public comparison graph, two losers with
uncompared mates cannot share a protection clique. The later mate
is dearer than the earlier loser. Thus if the total allowance for
exceptions and cliques is at most r, at least r pairs per shift
must be edges.

## A counting proof without entropy

Charge a path the sum of the public outdegrees of **all** its
vertices, including the terminal vertex. Total charge per shift is
at most the wire count S by disjointness. From a fixed start there
are at most 2^b possible destinations reachable with charge at most
integer b. Indeed unfold into a tree. At outdegree d > b discard
the node. Otherwise one may stop here or use one of d branches
with budget b−d, giving at most

    1 + d 2^(b−d) ≤ (1+d) 2^(b−d) ≤ 2^b.

Across shifts at most 2r · 2^b demands cost at most b. Taking
b = floor(log₂ r)−1 leaves at least half costing b+1 or more.
Hence S ≥ r floor(log₂ r).

## Entropy after preliminary comparisons

Here is the depth-sensitive version, allowing a preliminary transcript
T, including private coins, which chooses the network. Conditional
on T the active wires can still depend arbitrarily on the input.
In any experiment suppose m fixed source ports each demand a random
destination Yᵢ, and these demands always have vertex-disjoint
active paths of length at most h. Let S be the possibly random
wire count. Then, with binary logs,

    Σᵢ H(Yᵢ | T) ≤ m h log₂(1 + 𝔼 S/(m h)).                    (1)

The left side sums **marginal** entropies. A single random shift
may contribute its full entropy at every source.

Choose one path per demand by a fixed rule. Describe each path
by h successive choices. From the current vertex of public
outdegree d one may stop or choose an outgoing wire. After stopping,
pad deterministically. Reaching length h also stops automatically.
The chain rule bounds the entropy of the destination by the sum of
expected log₂(1+d) over these positions with d zero for padding.
The visited vertices at which choices are made are distinct across
paths and within a path. Their degrees sum to at most S. Concavity
over positions, sources and outcomes proves (1).

For one uniform shift without preparation, m = 2r and each entropy
is log₂ r. Rearranging gives the lower bound. More generally take
b independent copies in direct sum, with independent uniform shifts,
and n = 12br. If T uses a expected binary comparisons, the joint
conditional shift entropy is at least b log₂ r − a by the chain rule
for a decision tree conditional on its coins. The sum of individual
shift entropies is at least this large. Each occurs 2r times in (1).
Consequently

    𝔼 S ≥ 2br h ((r / 2^(a/b))^(1/h) − 1).

In particular any linear wire budget 𝔼 S ≤ Cn requires
a ≥ b(log₂ r − 6C/ln 2), even without a depth limit, by
ln(1+x) ≤ x. A finite public DAG can always be pruned to a finite
maximum depth for fixed transcripts. For unbounded random depths
use the same chain rule truncated at depth H, costing at most
𝔼 S/ln 2 bits, and let H grow. Equivalently apply the bound
conditionally to each fixed network. Choosing r sufficiently large
and fixed for C forces linear preparation on these direct sums.

## Matching construction on the promise

Let p = min(h,k). Divide the k ternary coordinates into p groups
of sizes differing by at most one. Use one layer of ports indexed
by group elements at each stage. At step j connect each index
to every index differing only in coordinate group j, allowing no
change too. For a given shift activate translation by its jth part.
Each stage is a permutation, so paths never merge. Use separate
networks for each multiplier and each orientation, reversing the
shift for right-to-left paths. Enable only the paths of the actual
orientations. This costs O(r p 3^⌈k/p⌉) wires. For h ≤ k this is
O(r h (r^(1/h)−1)), and for h > k it is O(r log r).

Include two further hubs. Enable one from all early winners to all
targets and late selectors, and one from all targets to late selectors.
The public graph allows all selector identities in these roles.
These extra paths respect the order and cover all remaining possible
exchanges. Their cost is O(n) wires and depth two. The construction
covers every orientation on the promise. For h = 1 one can use all
direct wires, with quadratic cost also necessary.

After the [coordinate probes](../adaptive-tests/SHIFT_PAIRS.md#the-cost-of-one-batch)
the shift is known. Replace the permutation layers by the two
directions of each designated pair, retaining the two hubs.
This is only a promise construction. An algorithm on arbitrary
orders must handle every order consistent with its observations.

## A separate barrier for quota presentations

Even without a depth bound every upper-quota presentation of this
matroid needs at least 2r² rows. Fix a shift, contract the early
winners by subtracting their row occupancy and restrict to targets.
Each designated pair violates a residual row of capacity one.
That row contains both endpoints and no third target, since either
endpoint together with any third target is independent. The target
trace of an original row does not depend on the shift. Every
designated pair across all shifts therefore needs a different row.
The same argument works for nonnegative upper quotas on cardinalities
after rounding capacities down to integers.

[Lean](../../LinearMatroid/NetworkShift.lean) checks path separation,
the destination bound for the unfolded tree and the final integer
wire inequality. The translation representation, entropy argument,
quota bound and matching construction are written proofs.
