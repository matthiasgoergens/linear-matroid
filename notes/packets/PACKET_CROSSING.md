# One exchange graph pays for all packet errors

Imagine moving every label forward to the price of the cheapest label
in its packet. A great many pairs can swap order. How many *different
losers* can become winners? At a node, each packet responsible for a
mistake needs its own row in a triangular exchange matrix. The rows
come from the **true** optimum, even though we never compute that
optimum during prediction.

This combines [run packets](RUN_PACKETS.md) with the
[exchange triangle test](../structure/DELAY_PACKS.md). There is no
promise on the order of weights.

## A sufficient condition on a matroid

Use a regular rooted hierarchy on n labels. Leaves have height zero.
All nodes at height h have the same number s_h of leaves below them,
and at each positive height they have the same number of children,
at least two. Assume 1 + log* s_h grows at most polynomially in 1+h.
This allows, for example, 2^s children of size s.

For a basis G draw x → y if x belongs to G, y does not, and replacing
x by y gives a basis. At node v let t_v(G) be the longest list of
arrows from outside v to inside v satisfying

    x_j → y_i is absent whenever j > i.

Rows and columns are automatically distinct. Suppose for every basis
G and every nonroot height h, for fixed C ≥ 1 and 0 ≤ α < 1,

    Σ_{v at height h} t_v(G) ≤ C (n/s_h) 2^(αh).             (1)

**Theorem.** Under (1), exact minimum basis optimisation takes O(n)
expected weight comparisons for every input, with free structural
work and public tie breaking. The bound is uniform for fixed C, α
and polynomial. One may search for the hierarchy without comparisons.

Only a single basis is used throughout each prediction. Different
nodes need not be budgeted at their separate worst bases. At a node
of large degree the hypothesis puts no additional test on arbitrary
unions of its children. Refining this tree into a binary tree and
testing every new edge would introduce such tests.

For instance, a uniform matroid has t_v ≤ 1 even for a perfectly
alternating order across a cut. More generally, a cover of incoming
edges by b complete bipartite subgraphs gives t_v ≤ b. Two diagonals
in one rectangle would force the forbidden cross edge. Thus the
[interface bit argument](../structure/INTERFACE_CORNERS.md) applies
with a total budget of C (n/s_h) 2^(αh) bits at each height, even
with large local tables. Another sufficient bound is the sum of
[paired widths](../structure/DELAY_PACKS.md#what-a-cut-measures)
over that height.

## Prediction on a minor

Keep the original hierarchy for a minor on m surviving labels.
Condition (1) passes to this setting with **n unchanged**. For
M/C restricted to S, lift a basis G by adjoining a basis of C and
extending to a full basis outside C ∪ S. Swaps on S are preserved
in both directions. A successful minor swap spans the same flat
after adjoining the basis of C, so the same extension works. A
failed swap is already dependent before the extension. This single
lift works simultaneously at every node.

Write P for the true strict cheap-first order of the survivors,
using positions as keys. Choose α < β < 1 and use

    ε = (1 − 2^(α−β))/(192 C),
    a_h = max(1, floor(ε (m/n) s_h 2^(−βh))).

Start with singleton packets. At each nonroot internal node group
the incoming packets in order of increasing minimum key into
consecutive groups of at most a_h labels, keeping each incoming
packet intact. Use the weighted median procedure of
[run packets](RUN_PACKETS.md#work-on-a-restriction-of-the-original-layout).
The first label of each new packet is its minimum. At the root
concatenate by minimum key. Call this conceptual order Q.
The [shuffle count algorithm](SHUFFLE_COUNTS.md#how-to-compute-a-shuffled-answer)
computes its exact greedy basis F without sorting the constituents.

## Which packet pays?

Let G be the P optimum. Every incoming neighbour of a loser y in
the exchange graph of G is earlier in P, and together they span y
by the fundamental circuit. This includes loops with empty witness.
If y belongs to F but not G, some neighbour must follow y in Q.
Otherwise the Q prefix already spans y.

For each such y choose x **latest in P among its neighbours following
y in Q**. This choice is for the proof alone.

At a grouping step write old(y) and new(y) for the minimum P key of
the packet containing y before and after the step. Keys only decrease.
They start at P(y) and finish at most at P(x), since y precedes x in
Q and final packets are concatenated by key. Therefore exactly one
step satisfies

    new(y) ≤ P(x) < old(y).

Charge y to its output packet at this step. The representative cannot
be charged since its key did not change. Also x is outside the node v
of this step. If it were inside, old(x) ≤ P(x) < old(y) would place
x first. All later steps preserve the relative order within v because
they keep its packets intact and in increasing order of minima.

At v take one charged pair per charged packet and list them in
increasing order of new key. For i < j consecutive grouping gives

    P(x_i) < old(y_i) < new(y_j) ≤ P(x_j),
    Q(y_i) < Q(y_j) < Q(x_j).

Thus x_j → y_i would contradict the maximal choice for y_i.
This is the required triangle. Each packet pays for at most a_h−1
labels. Summing over height h gives at most

    (a_h−1) Σ_v t_v(G) ≤ C ε m 2^((α−β)h)

promotions there. The geometric sum is at most m/192. Since F and
G have equal size this also bounds missed winners.

## Exact recovery and scope

The [sparse comparison estimate](RUN_PACKETS.md#pay-for-sparse-calls)
uses only packet sizes and the hierarchy. It gives expected cost
O(m (1+log(n/m))^D) for some fixed D. For a dual call in
[fresh repair](../repair/PREDICT.md), predict on the corresponding
primal minor in the original order and complement the prediction.
Complementation preserves distance and gives the correct orientation
for the reversed order. No second width assumption is needed.
The [repair summation](RUN_PACKETS.md#a-general-repair-observation)
now gives expected O(n) comparisons overall.

The same proof works if on every required primal minor there exists
a graph of earlier-to-later arrows whose incoming neighbours span
each loser except at most m/192 exceptions. Test (1) on this graph,
counting only triangles with sources increasing in P. The graph can
even depend on Q. Only promoted losers need the spanning property,
and for them a single reversed arrow suffices. Exceptions raise the
error bound to m/96. This leaves a concrete question for arbitrary
matroids. Can one find a cheap hierarchy with such witnesses, or
exploit their existence without finding the hierarchy?

[PacketCrossing.lean](../../LinearMatroid/PacketCrossing.lean)
proves the spanning witness, existence of a crossing, exteriority,
strict key decrease and the pairwise triangle implication under
explicit order invariants. The construction of the pass, counting,
minor lift and expected comparison bound above are written proofs.
[Finite checks](../../scripts/check_packet_crossing.py) use sorting
as an oracle and include a two-row triangle, all 8! Vámos orders
and 1,000 binary restrictions.
