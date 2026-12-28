# Long paths in a planar network cost a linear number of bits

[Loads on hidden rectangles](ROUTE_LOAD.md) give an obstruction to
hardness counting every possible route at once, even in nonplanar
networks. This uses a separate price experiment.

Consider a directed planar network on N vertices with hidden integer
prices nondecreasing along arcs. The graph and its orientation are
public. A request gives a target t and a public list of offers (s,z)
with s reaching t and price(s) ≤ z. The encoder sees an interval
[l,u] containing price(t). At least one offer satisfies

    l ≤ price(s) ≤ z ≤ u.

**Theorem.** The encoder can tell the decoder one number in each
requested interval using O(N+r) bits for r requests. Requests and
offers can be adaptive. Neither the intervals nor the prices need
ever become public. We allow ourselves to choose the routes between
the specified endpoints. The guarantee is independent of distance.

**Comparison consequence.** Suppose a menu of at most 2^C entries
describes such networks with labelled inputs and outputs, each of
size at most N. For any prescribed processing order, integer K ≥ 1
and 0 < ε ≤ 1, deterministic

    O((n log₂(K+2) + C + N)/ε)

weight comparisons suffice for the [forecast chain](FORECAST_CHAIN.md)
guarantee. For each entry whose input-to-output reachabilities all
point from cheaper labels to dearer ones, discard at most εn labels.
Each remaining reachable pair is certified or both labels are off
the chain and the later bracket lies strictly inside the earlier
one with fewer than 1/K as many ranks. The exceptional set may
depend on the entry. The direction relation can be dense.

For a matroid, for example, allow one such representation per basis
covering its fundamental exchanges, with C = n. Only the one at the
optimum needs to give correct directions on this input. This is
a preparation result. It leaves the nested exchanges and does not
give a linear solver for arbitrary matroids.

## 1. Give cheap addresses to local wires

We will add shortcuts a → b only for existing reachabilities, hence
price(a) ≤ price(b). Give every shortcut a distinct wire ID, allowing
parallel copies. The new graph need not be planar. Choose a route
for each reachable pair. The following quantity suffices, with an
arbitrary public reordering of the wires separately on each route.

    Σ over wires e of (2 + maximum zero-based position of e)

Use zero for unused wires and first occurrences for repeats.
The [wire ledger](WIRE_FORECAST.md) scans live offers from smallest z.
On rejecting z < l, signal a wire crossing z on the offer's route.
Save z on it and never cut that wire again. Its position in the
reordered route costs position + 1 bits in unary. The cut flag costs
one more. Each request costs at most two other bits. Indeed, if a
witness route has already been cut, the maximum saved number on any
offered route is at least l and at most price(t). Otherwise the
witness survives every fresh rejection in this scan. A zero-length
route cannot need a cut.

[CodedWire.lean](../../LinearMatroid/CodedWire.lean) proves the weighted
budget, scan correctness, unique decoding and unary addressing for
an arbitrary covering reordering satisfying the position bounds.
The graph construction and comparison application below are written
proofs.

## 2. Route between a few terminals

On any b designated vertices of a planar digraph we can supply
O(b log²(2+b)) shortcut wires giving routes of length O(log(2+b))
for every reachable ordered terminal pair. The bound is independent
of the size of the ambient graph.

We use the path separators and first/last contacts of
[Goranci, Henzinger and Peng, p. 11](https://drops.dagstuhl.de/storage/00lipics/lipics-vol087-esa2017/LIPIcs.ESA.2017.44/LIPIcs.ESA.2017.44.pdf#page=11)
in the tradition of Thorup's planar reachability oracle. We only
need shortcuts. Here are details to make terminal balancing and
route length explicit.

Work in one weak component. From a root take all vertices reachable
from it as layer 0. Then take all remaining vertices reaching the
current layer, then all remaining vertices reachable from that new
layer, alternating until done. Each prefix is connected. By closure,
cross-layer arcs go only from odd layers to adjacent even layers.
Thus each directed path lies in two consecutive layers (include a
singleton slice if necessary). Each terminal occurs at most twice.

For each slice contract its earlier prefix to a dummy root if
nonempty, ignoring later layers. A spanning tree can be chosen so
each root path consists of at most two directed stretches, ignoring
the dummy. Indeed the first layer grows from the prefix in one
orientation and the second from the first in the other. For the
initial slice start at the original root. Use the dummy only for
the embedding. All reachability tests below stay in the original
slice without the dummy.

Triangulate the underlying plane graph, retaining the spanning tree
and using added edges only for separation. Tiny graphs are immediate.
The duals of non-tree edges form a tree (they connect the faces
since a primal tree does not separate the plane, and Euler gives
the count). Assign each terminal to one incident face. Take a
weighted centroid face with terminal counts as weights. Use the
three root paths to its corners as separator, omitting the dummy.
Indeed each incident dual tree edge cuts off the faces on one side
of the fundamental cycle of its primal edge. That cycle is contained
in the separator vertices together with the dummy. A path avoiding
the separator therefore cannot join terminals assigned to different
branches. A terminal assigned to the centroid itself is on it.

Recurse in each branch of the dual tree on the terminals assigned
there, dropping terminals on the separator. Use the same global
root paths. The argument still applies to any path missed so far,
since the current branches are subsets of different branches at
this face in the full dual tree. Terminal counts at least halve.
A weighted centroid exists by walking towards any side with more
than half the weight until none remains.

At each call and for each of the at most six directed stretches,
connect every current terminal to its first reachable point on
the stretch and from its last point reaching the terminal, when
defined. For a path meeting that stretch the first contact of the
start precedes or equals the last contact of the end. On the sorted
distinct contacts add forward jumps by every power of two in index.
These cost O(k log(2+k)) for k current terminals and give paths
of O(log(2+k)) hops by binary expansion. Omit identity wires.
Summing by depth proves the claim. Each successful route uses just
one call, even if the search for it visited many.

## 3. Keep few inherited terminals

Recursively split a piece with m vertices, including a marked set
of ports inherited from its parent. Initially there are none.
Stop below a sufficiently large absolute cutoff. We can remove a
separator S of O(√m) vertices leaving two sides A,B without arcs
between them, each with at most 0.55m vertices and at most 0.55
of the old port count.

Here we use the [weighted planar separator theorem of Lipton and
Tarjan](https://doi.org/10.1137/0136016). To balance both measures,
first break the graph into fragments each carrying at most 0.001
of each original total. Split heavy fragments using the offending
measure, finishing vertex counts first and then port counts. Each
phase takes bounded depth by the two-thirds reduction, with at
most 1000 heavy fragments at each depth. Ignore a zero measure.
The union of separators still costs O(√m). Assign fragments to
two sides by independent fair coins. For either normalised measure
the variance of the first sum is at most 0.001/4. By Chebyshev and
a union bound both sums can simultaneously be within 0.05 of half
their respective remaining totals. This also controls the other side.

Children are induced on A ∪ S and B ∪ S. Each inherits all old
ports it contains and marks all of S. Above the cutoff child
sizes lie between 0.4m and 0.6m. The port count is O(m^0.6)
by induction since 0.55 < 0.4^0.6 and the additive term is O(√m).

At this node apply section 2 to the old ports together with S
inside the piece. At a leaf take every vertex as a terminal.
Use fresh wires for each node. This costs O(m^0.6 log²(2+m))
wires at a node, with O(log(2+m)) hops on a local route.

## 4. Only the two ends recurse

Fix an actual directed path. If both endpoints are terminals here,
use one local route. Otherwise if the path misses S descend into
its one child. If it hits S, route between its first and last hits
locally and descend for the prefix and suffix ending or starting
at those hits. When an endpoint is already a port, include it in
the local middle instead of descending on that side. The descended
pieces really are child paths since they stop at the first separator
vertex encountered from their end. At a leaf route locally.

Thus after branching there are at most two descending chains, each
with one port endpoint. Sort the wires on this route for signalling
by increasing size of their construction piece. The position of a
wire made at size m is O(log²(2+m)). Indeed on each chain at most
O(log(2+m)) nodes have size at most m, each with O(log(2+m)) hops.

Finally the total size of all leaves is O(N) despite duplication.
Send unit mass from the root in proportion to child sizes. Along
a branch the ratio of piece size to mass increases from N by factors
1 + O(1/√m). Their product stays bounded since sizes grow geometrically
when read upwards. The same O(N) size bound holds on any antichain.
Each dyadic size band meets a branch only constantly often, so the
whole address bill is at most

    O(N Σ_{j≥0} (1+j)^4 / 2^(0.4j)) = O(N).

This proves the online theorem. Use it in both orientations in
[the grid reduction](WIRE_FORECAST.md#from-requests-to-comparisons).
Reversing arcs preserves planarity. All graph choices, including
the routes, can be fixed publicly given the menu entry. No embedding
or paths have to be sent separately.

## 5. A smaller graph to test at the true optimum

In fact the network need only be planar **after grouping and
transitive reduction**. The grouping can use both the optimum
and the true order. Here is one canonical choice. Ignore isolates
and write s → t for fundamental exchanges from winners to losers.

* Let f(s) be the cheapest loser adjacent to s.
* Let h(t) be the dearest of the labels f(s) for s adjacent to t.

Use one node per distinct replacement f(s). Draw f(s) → h(t)
for each exchange, omitting loops. These arrows strictly increase
in rank. Take their transitive reduction, i.e. the Hasse diagram
of the resulting partial order. If its underlying graph is planar,
the linear preparation applies. Attach each s as an input leaf of
f(s) and each t as an output leaf of h(t), using distinct copies
even for the same label. All exchanges have routes. Every additional
reachability is truthful because along a route

    rank(s) < rank(f(s)) ≤ rank(h(t)) ≤ rank(t).

Why can the algorithm afford a menu for these unknown maps?
After giving the basis in n bits, give just the multiplicities
of the outputs of each map, in unary with a terminator per possible
output. For f, search for any assignment to adjacent losers with
the given counts. Its sum of output ranks is fixed by the counts
and each true choice is individually minimal. Thus it recovers f
exactly without knowing ranks. With f fixed we know the candidate
sets for h and the same argument uses maxima. Discard cyclic and
nonplanar menu entries. This costs O(n) bits even if each input
has linearly many choices. The guarantee is pointwise on orders
passing the test. One can include the reversed dual test too.

[ReplacementOrder.lean](../../LinearMatroid/ReplacementOrder.lean)
checks the multiplicity argument for minima (use reversed ranks
and disjoint copies for maxima), and the direction of arbitrary
paths, writing h(t) as f(g(t)) for a maximising neighbour g(t).

For example a complete bipartite exchange graph collapses to
one node. At the other extreme **every finite partial order can
occur**. In the binary representation [I | A] use one pair sᵢ,tᵢ
per index and put Aᵢⱼ = 1 exactly for i ≤ j in the partial order.
Process pairs in a linear extension, sᵢ immediately before tᵢ.
The greedy basis is all sᵢ since each tᵢ is already spanned.
The fundamental graph is exactly the specified support, f(sᵢ) =
h(tᵢ) = tᵢ, and the reduced graph is the original Hasse diagram.
This example limits the planarity test. It gives no lower bound
on finding the basis or on using other networks.
