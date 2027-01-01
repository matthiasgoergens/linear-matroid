# Routing feasible exchanges through a public network

Suppose the independent sets of a known n-label matroid are given
by upper quotas. Start with singleton labels and form sets by union.
Reuse any intermediate sets, and put quotas at any gates. Let S be
the number of wires (input occurrences in unions), h the longest
path length. With public tie breaking, exact minimum basis costs

    O((1+h) n log₂(2+S/n))

expected weight comparisons on **every** order, for n ≥ 1.
In particular a fixed-depth linear-size union circuit suffices for
linear comparisons. An input can occur in many gates and a gate can
have any number of inputs. Only wires count. Even two layers can
describe quadratically many incidences by sharing a large set.
The quotas must actually define a matroid. No RAM bound is claimed.

The argument also works without quotas. The learner needs a public
network but never needs to know which of its wires are active.

## The network theorem

Use distinct input and output ports for each label. A public directed
acyclic graph with these ports is sufficient if for **each** order
some subgraph satisfies both conditions at the true greedy basis G.

1. Every feasible exchange b → y from winner to loser has a path
   from input b to output y.
2. Every input-to-output path in the subgraph goes from a cheaper
   label to a dearer one.

Extra paths are allowed. The subgraph can depend on the entire order.
Call it the active graph. For this public network with S wires and
depth h the same displayed bound holds. As usual structural searches
can be exponential. For example one can test the condition by
enumerating all orders and subgraphs. Reversing the network and
exchanging ports handles the dual by reversing the order.

Minors inherit the same network with some ports forgotten. Extend
a minor order by putting all contracted labels first and deleted
ones last. Greedy takes a basis of the contracted set, the minor
optimum and a fixed extension over the deleted labels. An exchange
in the minor lifts with the same extension since every minor basis
spans the surviving set after contraction. Keep the active graph
for that order. This also works for public refinements of repeated
keys. Forgotten ports can stay as internal vertices.

### A small set of vertices to stop at

Use the [public graph test](RUN_BATCH.md#a-general-test-with-a-public-graph)
at a call with v live labels and m distinct keys. Keep its ε and
l = floor(m/512). Sort directly below a sufficiently large absolute
cutoff. Choose at most εl/4 public vertices called hubs. From each
live output y search **backwards** on the public graph, stopping
each path at its first hub, even if that is the output itself.
Record every encountered live input before stopping, and every
stopping hub. Let T bound the total number of these records, with
duplicates at one output removed. There is no charge for visits.

* Compare y directly to each recorded input, skipping self pairs.
* For each hub list all outputs recording it. Split this public list
  into chunks of size B = max(1,⌈4T/(εl)⌉), the last possibly shorter.
  Compare all pairs within each chunk.

There are at most εl/4 + T/B ≤ εl/2 chunks and O(T(1+B))
pair requests. The graph used in the test consists of these pairs.

**Why the comparisons work.** Ignore the active graph until the
analysis. For each loser y with any exchange partner outside its
public neighbourhood, choose the *latest such partner* a(y).
Follow an active path from a(y) to y. It contains a hub, since
otherwise the backward search would have recorded a(y) directly.
Assign y to its chunk at the last hub on the path. For another
loser z assigned to the same chunk, concatenate the active prefix
from a(y) to the hub with the active suffix from the hub to z.
Thus every nonadjacent exchange b → y satisfies

    b ≤ a(y) < z.

This is exactly the protection needed in the test. A loser with
no nonadjacent partner needs no sampled predecessor. Formally the
test can omit all such losers for free, since every exchange into
one is already preserved by the proxy. The error count in its proof
sums only over possible inversions. There are no ignored errors here.

### Paying for the graph

Take as hubs all vertices of indegree greater than
D = max(2,⌈4S/(εl)⌉). Their count fits by summing indegrees.
Backward search encounters at most 1+D+⋯+D^h vertices per output.
With K = 2+S/n and x = v/m, we have

    D = O(2+S/m),    T ≤ 2v D^h,
    log₂(2 + T(1+B)/m) = O((1+h) log₂(2+K n/v+x)).

Indeed S/m ≤ (K n/v)x. Batched set maxima therefore pay at most
the usual local comparison budget times 1+h. The graph test's
potential and geometric shrinkage are unchanged, giving the theorem.
The same proof gives linear comparisons whenever for every m above
the cutoff one can stop at at most εl/4 hubs and
record at most poly(n/m) inputs and hubs per output, regardless of
depth. It even suffices to bound the average over live outputs.

For example suppose the public network has O(n) vertices, bounded
undirected degree and the following separators. For any integer
t ≥ 1 we can remove at most Cn/t vertices leaving undirected
components of size at most C t^c for fixed C,c. Use the removed
vertices as hubs with t = ⌈4Cn/(εl)⌉, increasing to one if needed.
Each search visits only one component and its adjacent hubs, or
stops immediately. This gives linear comparisons at arbitrary depth.

## From unions to active paths

Make two copies of the union circuit. Travel forward in the first
and backward in the second. Join the copies at every quota by a
directed wire from first to second. Retain only the strongest quota
on any one gate. Discard empty gates. The network has O(S+n) wires
and depth at most 2h+1. Use separate terminal wires to disable
nonwinner inputs and nonloser outputs, increasing depth by two.

Use actual row ranks as capacities. For a tight row F, meaning
|G ∩ F| = r(F), give it the position of its last winner, or zero
with positions starting at one. Break ties by row ID. For each
loser y there exists a tight row through y whose price precedes y.
Indeed the fundamental circuit of y violates a quota. All proper
subsets are independent, so the row contains the whole circuit
and has rank its size minus one. Its winners are precisely the
other circuit members and all precede y. Also **every** tight row
through y contains every exchange partner b, or the exchange
would overfill it.

For each gate in the second copy choose the least-price tight row
reachable from that gate in the original circuit, allowing the gate
itself. If none exists, allow no incoming wire. Otherwise allow
one incoming wire carrying that choice. Use the joining wire if
the gate itself is chosen, or a reversed wire from a successor
on a path to the chosen row. That successor necessarily chooses
the same row, since its options are a subset containing the minimum.
So the backward copy consistently delivers one row per loser even
when paths share gates. Keep all forward wires in the first copy.

The active inputs reaching y are now exactly the winners in its
chosen row. They precede y by minimality of price and include
all its exchange partners by tightness. This verifies both network
conditions. In particular there is no need to encode a separate
routing decision for every incidence.

## What remains

Can we build such a network, or just the small backward records,
from the unweighted matroid for every instance? The construction
with one quota per circuit can be enormous. Even a small circuit
for one basis is insufficient if its wires depend on that basis.
The public searches must work without knowing which paths are active.

[Lean](../../LinearMatroid/RunNetwork.lean) checks the last-hub
decomposition, path splicing, the resulting comparison inequality
and the minimum-price implication. The circuit construction, graph
counts and recursive comparison bound are written proofs.

The [small-instance checker](../../scripts/check_run_network.py)
uses all four-label matroids in all orders with quotas on circuits,
flats or all nonempty sets. It checks active reachability and
the chunk inequality for 155,064 choices of instance and hub set,
including 312 groups with multiple assigned losers. These tests do
not check the asymptotic counts.
