# Two local solves certify decisions through every larger release

[Five arc-disjoint covers](../rivals/FIVE_PATHS.md) follow by deleting vertices to leave treewidth three.

[Short paths in improving exchanges](../batches/BANDWIDTH.md) give an exact
log-star rate in the hidden bandwidth of the improving graph.
The same note reduces two pointers to one with hidden exceptions.

[Cut loads](../cuts/CUT_LOAD.md) compress the external lists to cross-only
winners when a hierarchy is available.

Fix any matroid, a reference basis B and the true strict weight
order, cheap first. Build a bipartite graph H on all labels. Join
b in B to x outside B when B−b+x is a basis **and x is cheaper**.
The second condition matters. The ordinary fundamental graph can
be complete even when H is empty.

**Theorem.** If H has treewidth w, exact optimisation takes
expected O(n log₂(2+w)) comparisons on this order. In particular
bounded treewidth gives linear comparisons. The algorithm needs
neither H nor w as input. There is no requirement about any other
order or about the improving graphs of later minors. Choosing B
costs extra if it uses comparisons.

The main point is a local certificate for arbitrary matroids. It
extends the [zero-crossing case](IMPROVING_CUTS.md) to blocks with
neighbours outside, and replaces the full matroid connectivity in
[boundary propagation](../boundaries/BOUNDARY.md) by an order-dependent quantity.
All structural search is free.

## The two endpoints

Let F(V) be the free greedy winners on V when everything outside V
is forced to agree with B. Contract B−V and delete the other external
elements. The free rank is |V ∩ B|. In particular F(E) is the answer.

For a block U split its external neighbours in H into rows R inside
B and challengers C outside B. Compute

    L(U) = U ∩ F(U ∪ C),        D(U) = U ∩ F(U ∪ R).

Then **simultaneously for every V containing U**,

    L(U) ⊆ U ∩ F(V) ⊆ D(U),       |D(U) − L(U)| ≤ |R| + |C|.

Thus L(U) and U−D(U) are irrevocable decisions in all these solves.
Both extremes occur, so the difference is exactly the set of labels
that can change under partial releases.

To prove the first inclusion, consider a winning label z of U in
the left solve. At its greedy test the predecessor set P consists
of all rows outside U and the cheaper free labels in U ∪ C.
Every predecessor in the V solve is spanned by P. In fact the
contractions there are a subset of the external rows. The only
cheaper labels missing from P could be external challengers y
outside C. In the fundamental support of y at B every row of U
is cheaper than y, since otherwise y would be an improving neighbour.
Hence the entire support is already in P. Since z raises rank over
P it also raises rank in the V solve.

Apply this argument in the dual with complementary basis and
reversed order. Its improving edges are identical, the two sides
swap, and its free answer is V−F(V) by minor duality. This proves
the second inclusion.

The left solve takes exactly |B ∩ U| labels in total. Every winner
in C costs one place in U. The right solve takes |B ∩ U|+|R| labels.
Every loser in R frees one extra place in U. This proves the bound.

**Sharper count.** In fact the gap is at most the maximum matching
size of the edges crossing U. In the left solve match the winning
external challengers to the displaced rows in U. Use the
[feasible inversion matching](EXCHANGE_PACKING.md#a-feasible-inversion-matching)
between the reference and optimum in this minor, giving the reference
an artificial order with all its members first. It matches *all*
new winners to displaced rows by improving edges at the reference.
Restrict the matching to external winners. The dual argument matches
external losing rows to internal challengers. The two matchings
are vertex-disjoint and their sizes sum to the gap.

## Compose without paying for entire subtrees

Take any rooted hierarchy. A node owns some labels, possibly none.
Its block U consists of all labels owned by its subtree. Every label
is owned exactly once. Write d_U for the external neighbour count,
g_U for the actual gap and a_U for the number owned locally.

Process children first. In **each** parent endpoint problem, fix the
children's certified winners in and certified losers out. This is safe
because each parent free set contains every child block. The original
optimum satisfies all these fixings simultaneously, and every competitor
after fixing lifts to a competitor before fixing. In particular the
child certificates apply even when they disagree with B. We never
assume that the graph survives these fixings.

The two residual solves at U together involve at most

    2(a_U + Σ_{children T} g_T) + d_U

free labels. Restore the fixed labels and store the two masks within U.
The root has no external neighbours and gives the exact basis. Summing
over nodes, total solver input length is at most 2n + 3Σ_U d_U.
If the hierarchy was supplied in advance, all its neighbour sets
can be learned together by [cell coverage](../batches/CELL_SPAN.md). Each active
improving edge reports every pair (block, external neighbour) it
witnesses. Equivalently group by external endpoint and use
[group reporting](../batches/SPARSE_MAXIMA.md) separately in each direction.

## Obtaining the hierarchy from treewidth

First learn H exactly using the [guessed graph algorithm](../batches/BUCKET_GRAPH.md)
on all feasible exchanges, guessing every row cheaper than its
challenger. Its errors are precisely the edges of H. A graph of
treewidth w has at most wn edges. Indeed take a tree decomposition
with bags of size at most k = w+1, prune leaf bags contained in
their neighbour, and remove a vertex unique to a leaf bag. It has
at most w neighbours. Repeat, using any vertex in a single bag.
Thus learning H costs expected O(n log₂(2+w)) comparisons. Find
a minimum-width decomposition by unweighted search.

We give details to avoid paying w per label for a width-w tree.
For any nonnegative vertex weights, one bag separates the graph
into components each of at most half the weight. Assign each vertex
to a containing bag and move across tree edges towards a side of
more than half the assigned mass until none exists. After removing
the stopping bag each graph component lies in a single tree side,
by connectedness of the bags of each vertex and edge coverage.
Restricting all bags to an induced subgraph preserves the argument.

Start with U = E, and maintain d_U ≤ 4k. If |U| ≤ 4k own all of U
here. Otherwise consider the induced graph on U and its external
neighbours. Take two separator bags, balancing counts in U and
counts among the neighbours respectively. Let S be their union,
of size at most 2k. Own U ∩ S at this node.

Group the components after removing S by next fit with cap 1/2 on
both coordinates, using the original masses. Every component fits
alone. Start a new batch whenever adding the next component would
exceed either cap. Two consecutive batches together exceed half
in at least one coordinate. Pair
consecutive batches disjointly. There are at most two such pairs,
since two pairs exceeding half in the same coordinate are impossible.
Thus at most five batches suffice, including a possible unpaired
batch. Make each nonempty intersection of a batch with U a child T. All neighbours of T outside T are in S or in
the same batch among the old external neighbours. Then

    |T| ≤ |U|/2,       d_T ≤ 2k + d_U/2 ≤ 4k.

There are O(n/k) internal nodes. Charge each internal node one unit
shared equally among its labels. Going up from a label's last internal
node the charges decrease at least geometrically, starting below
1/(4k). Bounded branching gives O(1+n/k) total nodes. Both residual
problems at each node have size O(k), and their total size is O(n).
Sort each residual separately and use free greedy scans. This proves
the theorem, including the single-bag case.

For example the uniform matroid at a reference basis with just its
last member more expensive than every challenger can give a star.
The full fundamental graph is complete bipartite. More generally
at any reference basis with a forest of improvements there is no
need for a degree bound or a minor-closed promise.

If a width-w decomposition of a **supergraph** of H is available
before asking about weights, use its grouped hierarchy directly.
There are O(1+n/k) nodes and O(n) external neighbour occurrences,
so all actual boundary sets take expected O(n) comparisons by
coverage. One can even use the supergraph boundaries themselves,
since the lower proof only needs to include every neighbour and
each endpoint remains a legal release. The [general solver](../general/CHANNEL_RAMPS.md)
on each O(k)-size residual then gives expected
O(n log₂(2+log₂(2+w))) comparisons. This last improvement depends
on the channel argument. The exact-graph theorem above uses only
set extrema and sorting.

## Large treewidth with small separators

There is also a linear bound when H has bounded maximum degree and
admits the following recursive separation. In each remaining block
of m vertices, remove at most C m^α vertices, leaving components
of size at most ρm, where α < 1 and ρ < 1 are fixed nonnegative
constants. Stop at any fixed bounded size. For example square grids
allow middle rows and columns as separators.

Learn H in expected O(n) comparisons since it has O(n) edges.
Find a hierarchy by structural search, with removed labels owned
by the separating node and components as children. To pay for
sorting the two residuals per node, weight each term of the volume
bound by O(log₂(2+m)), since bounded degree makes both problems
O(m). The owned-label charges at internal nodes sum to O(n).
Indeed the charge per descendant label there is at most
O(m^(α−1) log₂(2+m)), summable up any geometrically growing path.

For each occurrence of an external neighbour at a descendant,
charge a witnessing edge to the ancestor where its external endpoint
was removed. No edge can run between sibling components. An edge
charged at size m contributes to at most O(log₂(2+m)) descendant
boundaries, on the path to its other endpoint. This also pays the
child gap terms at the corresponding parents. The weighted charge
at the ancestor is O(m^α log₂²(2+m)) by bounded degree, still
summable by the same per-label argument. Leaves contribute O(n).
This conclusion also allows the unweighted matroid to be highly
connected across the chosen cuts.

## Verification and limits

[Lean](../../LinearMatroid/ExchangeBoundary.lean) proves the one-sided
greedy implication with spanning supports, the dual bracket logic,
count arithmetic and a finite forest bound for solver volume.
The dual identification, matching application, tree construction
and algorithmic composition are written proofs.
Run `python3 -B scripts/check_exchange_boundary.py` for exhaustive five-label
binary checks and random Vámos tests of the recursive fixings.
They use direct greedy and an explicit improving graph.

Finding a basis with such an improving graph on arbitrary inputs
remains open. A poor choice can give a complete bipartite graph
even for uniform matroids. Only weight comparisons are charged.

[Support sweeps](../exchanges/SUPPORT_SWEEP.md) allow arbitrary certified predecessors in the treewidth and five-path arguments.
