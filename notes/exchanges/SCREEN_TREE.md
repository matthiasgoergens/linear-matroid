# Screen overlapping regions in parallel

[Charging failures to rank loss](SCREEN_DEFECT.md) strengthens the bound by keeping the supplying rows fixed in each graph.

[Freezing one triple](FROZEN_SCREENS.md) limits the number of failed
passes when the failures have many contacts in common. Separate dense
regions can have very different contacts. Here **the longest sequence
inside one highly connected region** suffices. The algorithm can work
on many regions at once, even when a pair belongs to several regions
and moves between them during the run.

## Local condition on one input

Use the notation and degree assumption of [balanced path cancellation](PROJECTION_PORTS.md#result).
In particular only the improving exchanges between changed rows X
and changed columns Y have maximum degree two. Use both orientations.
For a row z let N(z) be its cheaper neighbours in Y. Mark z when
|N(z)| ≥ 3.

Consider simple graphs on subsets of Y. Each edge is a pair in some
N(z), with distinct supplying rows for different edges. For integer
d ≥ 1 consider only graphs with more than 2d vertices that stay
connected after removing any at most d vertices.

In one such graph take a sequence of marked rows with triples
Tⱼ ⊆ N(zⱼ), each triple containing an edge of the graph, and require

    N(zⱼ) ∩ ⋃_{l<j} Tₗ = ∅.

The third vertex can be outside the graph. The row witnessing a
triple need not be the original supplier of its edge. Let h(d) be
the maximum sequence length over single graphs and both orientations,
zero if none qualifies.

**Theorem.** For every d the same algorithm takes expected

    O(n (1 + log₂ d + h(d)))

comparisons. In particular bounded d and bounded local sequence
length give linear cost with no bound on the number of regions,
global sequence length or edge connectivity. Neither parameter nor
the hidden graphs are supplied. As before, choosing a reference
basis is extra. Verify the final basis and fall back if necessary,
interleaving the general solver to cap costs off promise.

### A family with shared vertices

Use the [binary path](CHANGED_PIVOTS.md#why-a-constant-number-of-rounds-is-too-much-to-expect).
Put two hub columns first in path index order, followed by s groups
of s consecutive columns each, s ≥ 8. For each group add one extra
unit row per pair in the group together with the hubs, putting ones
in **the entire group and both hubs** on every such row. Order all
columns before the extra rows and those before the original rows.
Triangularity on the original rows gives the optimum consisting of
the columns and extra rows. The changed graph is still a path.

The pair graph can contain s cliques of size s+2 sharing the hubs,
so even their union has edge connectivity at least s+1. Indeed a
nontrivial cut splits at least one clique. Choosing triples strictly
inside successive groups gives a global sequence of length s.

Yet h(3) ≤ 2. Apart from the hubs, edges crossing a boundary between
consecutive groups can only be the one path edge at that boundary.
Deleting the hubs and one endpoint of that edge separates any two
groups with surviving vertices on opposite sides. More explicitly,
if a qualifying graph spans groups, cut after its first represented
group and remove the endpoint on the side with at least two nonhub
vertices. Both sides retain a vertex. Thus a qualifying graph lies
in one group plus the hubs. Only one triple can come from that group,
since the rows there have identical contacts. A triple from any other
group must use both hubs to contain an edge there, so there is at most
one such triple. No reversed row is marked.

## Keeping the histories separate

Retain the alternating [projection cache](PROJECTION_CACHE.md) and
all [tests through the choice of one representative per key](PROJECTION_PORTS.md#from-visits-to-distinct-pairs).
Only the final screen changes. Number passes i from zero. There are
vᵢ ≤ 2k/2^i exposed ports at pass i, where k = |X|. Set

    tᵢ = 2^floor(i/4).

Keep separate trees in each orientation. Put a key into a graph
for the pass in which it first appears as a representative key.
Keep that graph fixed forever, even when a key temporarily disappears.
A later representative with the same key uses the same graph.
There are at most i+1 graphs in use and at most n historical keys
altogether: a row can supply only one key, as the certified set grows
and reaching three certified contacts retires it.

At each pass refine each graph's binary tree. The root contains the
whole graph. At a leaf with more than 2tᵢ vertices admitting a vertex
separator of size at most tᵢ, split into two proper induced subgraphs
sharing the separator, with no edges between the private sides.
Recurse until impossible. Retain both copies of every edge inside a
separator. All this is unweighted work. Descendants inherit their
parent's frozen set. We never merge nodes.

### Routing the current representatives

For each graph start with the set of ports active in that graph
(endpoints of its current representative keys). At a node intersect
this set with its vertices. Write s for the size and t = tᵢ.

* If s ≤ 2t, set aside the assigned edges for this pass.
* At a split, if one child contains the whole active set, visit just
  that child. Otherwise visit both, assigning each edge to one child
  containing it. Use the intersected vertex sets even if some of their
  vertices have no remaining assigned edge.
* At an unsplit leaf with s > 2t, skip assigned edges touching the
  inherited or locally frozen set. Screen all other assigned edges
  as a block on their own endpoints. Call this a submission if it
  is nonempty.

Use [lifted screens](PIVOT_CLAWS.md#lifting-the-screen-on-any-matroid)
with one shared batch of minima for all lifts. Certify all returned
winning columns. Count successful retirements. At each submission
with a failed lift freeze one exposed triple as in
[frozen screens](FROZEN_SCREENS.md), locally at this leaf. Its two
known contacts form an assigned edge. A later failure here or in
a descendant avoids the entire triple because the certified set
only grows and we skip keys meeting frozen contacts.

## Accounting

### The cost outside failed submissions

For one graph with s active vertices at the root, the pruned
traversal has at most max(1,s−t) small leaves and total active
size at most 2(s−t)₊ over large leaves. At a genuine branch the
child sizes a,b are strictly smaller than s, with a+b ≤ s+t.
The two assertions follow by induction: when a child has size at
most t use the strict decrease on the other child. Unary steps
preserve the active size. Ignore graphs with no active vertices.

Small leaves thus set aside at most 2t²s distinct edges. At most
3i frozen vertices occur on a history, so large leaves skip at most
6is edges. Successful submissions leave at most 2s unretired
representatives in total, by the projected rank bound. Summed over
the run the cost of these three allowances is

    O(Σᵢ (i+1)(tᵢ² + i + 1) vᵢ) = O(k).

The [visit inequality](PROJECTION_PORTS.md#total-cost) charges all
other visits to O(n) initial and retirement costs or to the number
of representative occurrences in failed submissions. We count the
latter next. Screening costs expected linear comparisons in the
active population per pass, since submissions use disjoint rows
and at most two endpoints per row.

### A pair can switch sides

Call an internal node a fork when both its child subtrees have
received a submission, possibly at different times. **The number
of new forks in a pass is at most the number of submissions in
that pass.** Insert the submissions one by one. Each can complete
at most one new fork, since at every higher ancestor the newly
completed fork already had a submission below it. A submission at
a node before it split does not count for either child.

When a node first forks in pass i, its separator has size at most
tᵢ by monotonicity. At most tᵢ² distinct keys can ever appear on
both sides, even in the distant future. Charge this entire allowance
now. Each submitted leaf has more than 2tᵢ active vertices, so
the total allowance over the run is at most

    Σᵢ tᵢ² · 2(i+1)vᵢ/(2tᵢ) = O(k).

This charge is why the algorithm may route a shared edge differently
from one pass to the next.

### Failures along a chain

The first O(log₂ d) passes together cost O(n log₂ d). Subsequently
tᵢ ≥ d. Fix a key. In any chain of nodes in which it occurs in
failed submissions, start at the first such late submission. Its
full leaf graph qualifies in the definition of h(d). All later
failure triples on this chain contain edges of that same graph,
and avoid all earlier triples on the chain. Thus there are at most
h(d) such occurrences, including repeats at one node.

If the key occurs in both child subtrees it uses one of the fork
allowances above. With b such branches, its occurrences are covered
by at most b+1 chains, by taking a path to each terminal occurrence.
Summing over keys costs at most h(d) times the number of historical
keys plus h(d) times the total fork allowance. This proves the bound.

The argument still allows a single highly vertex-connected region
with a long sequence of independent failures. No global linear bound
is known here.

[ScreenTree.lean](../../LinearMatroid/ScreenTree.lean) checks the
pruned traversal bounds, the binary update inequality for new forks,
the per-key chain count and the separator charge. The construction
of the trees from matroid tests and the overall algorithm are written
proofs.
