# One forest covers a matching at the optimal description cost

[Packet clocks](PACKET_CLOCKS.md) cover every edge simultaneously with
O(n) description bits and O(H) occurrences per label.

[Reusing degrees](../general/LOAD_REPLAY.md) allows the graphs and the underlying matchings to change across public splits.

Write H = 1 + log* n with binary logs. Take a known bipartite graph
on n labels, directed from winners to losers. Consider any strict
order in which every arrow points forward. A **truthful list** has
distinct labels. Every winner preceding a loser on the list must
actually be cheaper, whether or not they are adjacent. The list
covers these forward pairs.

**List theorem.** There is a public menu of size

    2^O(n log₂(2H))

such that for every such order and **every matching** in the graph
one entry covers the entire matching with truthful lists using each
matched endpoint exactly once and no other labels. More generally
any t selected edges can be covered in volume at most 2t, using
O(n + t log₂(2H)) bits. The edges can be chosen in hindsight.
[Sibling order](SIBLING_ORDER.md) gives a matching worst-case lower
bound on description length at linear volume, even for binary
matroids, even for covering just a fixed positive fraction.

**Comparison theorem.** On every matroid, prescribe any processing
order, an integer K ≥ 1 and 0 < ε ≤ 1. In deterministic

    O(n (1/ε + log₂(2H) + log₂(K+2)))

weight comparisons, get a sorted chain and an open bracket between
chain labels or sentinels for every omitted label. Outside some set
of at most εn labels, every exchange at the actual optimum is either
certified in the right direction or has both endpoints omitted and

* the later bracket lies strictly inside the earlier at both ends,
* it contains fewer than 1/K as many actual ranks.

Later means later in processing time. The algorithm need not know
the exceptional set. The result holds simultaneously for every true
graph in a public menu of at most 2^C bipartite graphs with roles
specified, for O(C/ε) extra comparisons. Use all candidate bases and
their fundamental graphs for the matroid statement.

This improves [cap packing](CAP_PACKING.md) from log log n to log H
and makes the accuracy and shrinkage charges additive. In particular
we can take K = H and ε = 1/log₂(2H) for O(n log₂(2H)) comparisons.
It does **not** solve arbitrary matroid optimisation. The nested
edges may still have a large matching. Nor does the menu lower bound
apply to every comparison algorithm for this preparation.

## 1. Build all the lists before selecting occurrences

On a connected component of size m above a fixed cutoff take
a = ⌈log₂ m⌉³ and run [closing components](../general/SEAL.md). Start with
isolated winners. Insert losers from cheapest to dearest with edges
to all present neighbours. If the component just formed exceeds a
vertices, remove it as a closed block. Its last loser is its trigger.
The remaining components are terminal blocks. Number closed blocks
in removal order from one and put terminal blocks last in public order.

Every edge stays inside a block or goes from an earlier closed block
to a later block. In the latter case the loser was inserted strictly
after the earlier trigger. Each winner of a closed block is cheaper
than its trigger, since it has a neighbour in the block.

Make **one list** in this call. Give every winner its block number,
every trigger its own block number, and any other loser the greatest
block number of its strictly earlier neighbouring blocks, default zero.
Order by these numbers with winners first on ties, then by ID.
Every winner preceding a loser has a closed block whose trigger is
no dearer than that loser. This proves truth even for nonedges.
The list covers all crossing edges and all edges incident to triggers.

Remove the triggers. Within each block recurse separately on the
induced connected components. These have size at most a because just
before a trigger was inserted all active components had size at most a.
At the cutoff use the actual order as a single list. All edges are
now covered. Nodes at each depth are disjoint and the depth is O(H),
since two successive reductions eventually give size at most log₂ m.

## 2. Encode all levels together

A fresh linear description in each call would cost O(nH) bits.
Instead build a forest **bottom up**, using the same graph throughout.
At a leaf take a spanning tree. In an internal call, inside each
block, extend the union of its child forests to a spanning tree of
that block, including its trigger if present. This extension may
also need edges inside a terminal block, since its child's forest
can have several trees. Return the union over the blocks.

Each edge added anywhere survives to the root forest. At each endpoint
record just the depth at which the edge was added. Send the number
of occurrences at each label in unary, then the depth of each occurrence
using O(log₂(2H)) bits. There are fewer than 2n occurrences for n > 0.
**No edge identities or pairings of occurrences are sent.**

Decode top down. When a call at depth j is reached, at each of its
labels count the depths ≥ j. These are exactly its returned forest
degrees. A deeper occurrence at that label belongs to a descendant
of this call. An edge added in an ancestor has smaller depth.

Find any acyclic realisation of the degrees in the induced graph.
It recovers exactly the block sets. Indeed at every prefix of the
true block order, the sum of winner degrees equals the sum of loser
degrees there. Crossings can only go out. Thus no edge in the
realisation crosses. It has exactly the right total edge count to
connect each block. This is the [one-level lemma](../../LinearMatroid/SealForest.lean)
applied to the filtered endpoint records.

At each internal node send the ordered trigger IDs using local indices,
with a count. This specifies the block order and recursion. It costs
O(m/log₂² m) bits including the count. The sum is O(n) since log size
at least halves along a path above a sufficiently large cutoff. Send
the bounded leaf permutations in O(n) bits.

For t requested edges, first mark their endpoints in an n-bit mask and
apply the entire construction just to the graph induced on those ≤ 2t
labels. For each requested edge choose a covering node. At each endpoint
send the depths of nodes that were chosen for it, again with unary
counts. A label belongs to at most one node at each depth. Keep just
those occurrences, retaining their relative order within each list.
This proves the list theorem. In particular two edges using the same
source need not use the same list.

The common graph matters. This proof describes the tree built from
one fixed graph and order. It cannot simply replace the price messages
in [the general solver](../general/FLOOD.md), where public splits can change
the basis and the graph for the next call.

## 3. A logarithmic cost for fine grids

In the [online merge lemma](ONLINE_MERGE.md) take p hidden sorted
prices, u public threshold insertions and r predecessor/successor
requests. For any integer k ≥ 0 the same code costs

    O((1+r)(k+1) + (p+u)/2^k)

bits. This is a causal bound, even if thresholds arrive in response
to earlier answers. Charge even peeling a singleton as a split.
There are at most two binary splits on the price lists and two on
the threshold lists per request. Sum the existing split inequality
with potential Φ(x) = 2 floor(log₂(x+1)). Insertions increase potential
so the split bits cost at most six per split plus the sum of **final**
potentials. For any x ≥ 0,

    Φ(x) ≤ 2k + 2x/2^k.

Indeed if floor(log₂(x+1)) = k+j with j positive then x ≥ 2^k j.
There are at most 2+4r final lists counting empty ones and their total
size is at most p+u. Thus over O(t) clients with O(t) price occurrences,
O(t) requests and O(t(K+2)) insertions, k = ⌈log₂(K+2)⌉ gives
O(t log₂(K+2)) bits in total.

## 4. Turn the description into actual comparisons

Use the [deterministic forecast chain](FORECAST_CHAIN.md). A fixed
decoder with a tape of at most D bits can predict one rank before each
arrival or abstain. With 2bn comparisons, every tape scores at most
(D+1+n)/b omitted arrivals whose reported bracket contains its prediction.
The tape may be chosen after the run. It pays 2n+1 bits for the
insertion tree, making the ranks of past chain insertions available.
The decoder sees the past transcripts. It never needs future brackets.

Call two omitted endpoints mutual if both ranks lie in both brackets.
Suppose t distinct later labels each have an earlier mutual neighbour
violating the nesting conclusion. Select one witnessing edge per later
label and apply the list theorem. This is where allowing arbitrary
edge sets matters. A single earlier endpoint can witness all t failures.

For each list give every position the hidden price equal to the largest
true rank of a winner up to that position, default zero. On a covered
edge **both prices** lie between the two true ranks. Mark the target
occurrence for each selected edge. At a marked arrival, query the online
merge client for that list at the target's price. After each omitted
arrival insert into each of its lists the endpoints of its integer
rank interval and the starts of the nonempty pieces of a balanced
partition into K consecutive pieces. Skipping duplicates is harmless.

The later interval contains an earlier grid point. Both intervals
contain the target price, so failure of strict inclusion gives an old
endpoint. Otherwise an interval of length at least the earlier length
divided by K cannot fit in a gap between grid points. Hence either
the predecessor or successor at the target price is in the later
interval. One tape bit chooses it **before** the current comparisons.
The rank of the target itself need never be given to the decoder.
The grid can be formed after each report because the bracket boundaries
are earlier chain pivots or sentinels.

Including marks, roles, graph, insertion tree and merge messages costs

    D ≤ C + O(n + t(log₂(2H) + log₂(K+2))).

Use t = ⌈εn/3⌉ for n positive and b = 1 + ⌊(D+1+n)/t⌋ with a fixed
integer upper bound D. The t hits would contradict the forecast
guarantee. Thus fewer than t targets need removing per true graph.
The two final searches of [forecast chain](FORECAST_CHAIN.md#applying-the-mechanism)
settle incident chain comparisons and nonmutual unnested pairs outside
two more exceptional sets of size at most εn/3 each. They cost
O((C+n)/ε) and use the original graph menu, not the list descriptions.
This proves the comparison theorem.

Alternatively use the [posterior experiment](PRICE_CONTACTS.md) with
m bits per light report. Mark every such later target, giving a random
count T. Sending t and the same description saves m bits per hit against
the public conditional law. The [likelihood argument](PROXY_BUDGET.md)
therefore gives m E T ≤ C + O(n + E T log₂(2H(K+2))). For the optimum
graph with C ≤ n, m a sufficiently large multiple of log₂(2H), and
K = 2^⌊γm⌋ for sufficiently small absolute γ > 0, E T = O(n/m).

## Checks

[Lean](../../LinearMatroid/ForestLists.lean) checks the local forest decoding
from filtered endpoint messages, the forward direction inequality and
the scaled online split ledger. The recursive encoding, grid application
and algorithmic composition are written proofs. Run
`python3 -B scripts/check_forest_lists.py` for 52,251 compatible graph/order
cases through three vertices per side. It uses half-size caps to
exercise recursion at small sizes and checks every acyclic realisation
of each local degree vector.

[Refining both endpoints](FOREST_RADIUS.md) uses one hierarchy across many rounds on a fixed chain.
