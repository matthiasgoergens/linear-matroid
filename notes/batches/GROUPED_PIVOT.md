# Vertex covers with many copies of the same key

The [tree of charges](TREE_CHARGES.md) may split one key into a
different vertex for each of many row groups. A direct application
of [pivot descent](../certificates/PIVOT_DESCENT.md) would count all those vertices.
Here is how to count just the underlying labels.

**Theorem.** Partition a public bipartite proposal graph into n
groups of vertices. Each group has one weight and lies on one side.
Assume that between any two groups the proposals form a matching.
In other words each vertex sees at most one copy of any given label.
An edge is active when its row is dearer than its key, with fixed
ties. For fixed positive ε we can find a vertex cover of expected
size at most (1+ε) times optimum τ in expected O(n + τ)
comparisons. This is O(n) when the rows are singletons. We count the actual selected vertices in the
objective, including copies. The additive term counts groups.

The linear bound also holds if all rows are singletons and keys
have a fixed positive integer cost k. Use k separately ordered
groups of copies per original key. For each key vertex duplicate
its edges to its k twins, one per group. Each pair of groups still
induces a matching. Select a key vertex only if all its twins are
selected. Feasibility and equality of optimum costs follow directly.

## One grouped scan

Permute the groups uniformly. Visit all vertices of a group
consecutively in arbitrary order. As in the [ordinary scan](../certificates/PIVOT_COVER.md),
a live vertex keeps itself and retires all its live neighbours.
The retired neighbours, called victims, cover every active edge.

For an active edge xy, fix the order of all groups except those of
x and y, and fix the two insertion positions. If x's group goes
first, x takes y exactly when both are live just before that group.
The group is independent and no other member of it can take y.
Interchanging the two groups leaves this test unchanged and reverses
the direction. Thus the probability f(x,y) that x takes y equals
f(y,x). The load at a vertex is its victim probability, at most one.

The subtlety is the cost of finding all victims when there are far
more copies than labels. First suppose every row is a
singleton. With m groups in the current call, the scan costs
expected O(m) comparisons.

1. Recurse on the first h = floor(m/2) groups. The empty and
   single-group cases need no comparisons.
2. Test each suffix vertex for an active edge to a kept prefix
   neighbour. Guess that the vertex itself is the minimum or maximum
   against the relevant neighbours as appropriate. Use
   [sparse extrema](SPARSE_MAXIMA.md) on all these sets together.
   Every wrong guess identifies a victim, even if many sets have
   the same central label. The expected number of victims is at
   most twice the matching LP value, by the load identity. With
   singleton rows it is at most 2m.
3. On the surviving suffix, correct the proposed comparisons and
   finish the scan for free. The expected number of surviving active
   edges is at most the matching LP value. Indeed for xy to survive,
   both groups must be in the suffix and x,y live after the first h
   other groups. If that is possible, every placement of x's group
   in the prefix and y's in the suffix lets x take y. Compare the
   counts (m−h)(m−h−1) ≤ h(m−h), then sum f over edges.
   [Graph correction](BUCKET_GRAPH.md) coalesces repeated label
   pairs and costs expected O(m plus the number of errors).

The recursive prefix has uniform order given its set of groups.
With singleton rows the local costs sum geometrically. Repeated
groups representing a common weight use a fixed known tie order.

## Scope and descent

For two split sides the same proof gives O(n + Σ τᵢ) expected
comparisons, where the sum uses expected matching values in the
nested prefix subproblems. Each is at most the expected number of
vertices of a fixed optimum cover that land in the prefix. This
is at most its group sampling fraction times the original optimum τ.
Hence the general bound for a scan is O(n + τ). The same bound
holds for each band in descent, which uses only subgraphs.

The [descent proof](../certificates/PIVOT_DESCENT.md#descent) needs exactly the
symmetric edge probabilities and the victim loads just proved.
Its potential starts at most D²τ regardless of the number of copies.
Use fresh group permutations in each band. The rounded bipartite
cover therefore has the stated approximation guarantee.

[Lean](../../LinearMatroid/GroupedPivot.lean) checks the within-group
victim test and the swap identity. The probability, comparison and
descent arguments above are mathematical proofs.
