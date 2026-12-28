# Linear comparisons from excluding a fan and a staircase

**Update.** [Three unavoidable families](LAMINAR_OBSTRUCTIONS.md)
allow the staircase exclusion to be replaced by excluding one laminar
matroid and the dual of one laminar matroid. This gives exact expected
linear comparisons.

**Theorem.** Fix p,h. Every n-element matroid with neither M(Fₚ)
nor Sₕ as a minor admits exact minimum-basis optimisation in
expected Oₚ,ₕ(n) weight comparisons on every input. Here Fₚ is a
path on p vertices with a universal hub and Sₕ is the nested
staircase with quota j on the first j pairs. In particular for
binary matroids excluding one fan suffices. No representation
is needed. Ties use a fixed label order. Unweighted computation
is free and may include exhaustive search.

We avoid the tiny nested brackets left by the
[common-price theorem](STABLE_CONTACTS.md). The key is a graph
lemma about a binary tree of connected sets. It applies to the
matroid **before** seeing any comparisons. We then use the hidden
partition algorithm of [SEAL](../general/SEAL.md).

## 1. A binary tree inside a graph

Give each node of a full binary tree a nonempty connected vertex
set. Each child's set is contained in its parent's. Sibling sets
are disjoint and anticomplete, meaning no edge runs between them.
All heights below count levels, so one node has height one.

**Graph lemma.** In bipartite graphs excluding a fixed induced
path and a fixed induced half-graph, these heights are bounded.

Fix a bound L ≥ 1 on the number of vertices of an induced path.
For each tree node a choose a vertex v(a) of its set. For each
strict ancestor a of b fix a shortest path P(a,b) between their
vertices inside a's set. This is induced and has at most L vertices.
Pad by repeating the last vertex to length L. We say vertices
touch if they coincide or are adjacent.

Colour each chain of four distinct nodes a < b < c < d
by the L by L Boolean matrix of touches between P(a,b) and
P(c,d). There are finitely many colours. By the elementary thinning
argument below we can pass to an arbitrarily tall full binary
subtree with all these matrices identical, if the initial height
is sufficiently large. We can skip levels. Incomparable nodes
remain incomparable.

**If the matrix is zero**, follow one branch and concatenate the
paths between successive chosen nodes. Paths with indices differing
by at least two are disjoint and anticomplete. In the subgraph
induced on their union, the distance from the first vertex to the
last grows with the branch length. Indeed assign each vertex the
least path index containing it. Neighbours differ by at most one
and the last vertex can occur only on the last two paths. A shortest
path in this union is induced in the whole graph. This contradicts L.

**If an entry is one**, take disjoint successive pairs of spine
nodes aᵢ < bᵢ, continuing down one child of bᵢ to aᵢ₊₁.
Down the other child of each bᵢ take two nodes cᵢ < dᵢ.
Let xᵢ be the specified position of P(aᵢ,bᵢ), and yᵢ the specified
position of P(cᵢ,dᵢ). Then

    xᵢ touches yⱼ    exactly when    i ≤ j.

For i ≤ j this is the common matrix on a chain. For i > j the
paths live in incomparable sets. Distinct rows have distinct x's
by the different touch patterns, and likewise for y's. The y's lie
in pairwise anticomplete sets. Since xᵢ touches yᵢ it cannot equal
any other y. Use the even x and odd y positions starting at zero.
Then 2i ≤ 2j+1 exactly for i ≤ j, and cross-side
touches are actual edges. We have an arbitrarily large half-graph.
All x's lie on one side of the bipartition since they have a
common neighbour, and similarly for the y's, so it is induced.

### Thinning chains without a tree Ramsey theorem

A subtree here is an embedding preserving both strict ancestry
and incomparability. For a fixed number of colours and k positive,
a sufficiently tall complete binary tree coloured on its k-node
chains contains an arbitrarily tall such subtree with constant
chain colour.

For vertices and two colours, height r+b suffices for a red tree
of height r or a blue tree of height b. Height zero is empty.
If the root is red, use induction with r−1,b in both children.
Either a child gives the blue tree or the two red trees can be
joined under the root. Reverse the argument at a blue root.
Repeat for each colour versus the rest.

For k+1 first make the colour of a chain depend only on its first
node. To do so to any target height m+1, keep the root v. In one
child apply the k-node result to the colour obtained by prepending
v. Ask for a homogeneous tree tall enough that in **both** its
child subtrees we can perform the first-node construction to
height m by induction. Attach those two results below v. All
chains starting at v have a common colour and all others lie in
one of the two results. This proves the intermediate claim, with
arbitrary colours on vertices starting no long enough chain.
Finally thin by vertex colours. No uniformity across levels is
assumed.

## 2. Lift the whole tree through minors

For a connected matroid M define its height by the largest full
binary tree rooted at M whose children at every fork are nonempty
connected matroids N₀,N₁ with N₀ ⊕ N₁ a minor of the parent.
Allow singleton leaves. For arbitrary M use the maximum height of
a connected minor, zero on the empty matroid. This last definition
is minor monotone and invariant under duality. In the connected
case a tree in a connected minor can have its root replaced by M.

A single basis of the root realises the whole tree in its
fundamental graph. Choose bases from the leaves upwards. In the
direct sum take the union of the two chosen bases. For a minor
obtained by contracting C and deleting D, lift the chosen basis
by adding a basis of C, then extend to a basis of the parent
using elements of D. Exchange tests between surviving elements
are unchanged. Indeed a successful exchange in the minor replaces
a basis of the restriction before extension by another spanning
the same flat. A failed exchange is already dependent there.
Thus the fundamental graph induced on the retained labels is
exactly the desired graph. The two child sets are anticomplete,
and every node induces a connected graph by the fundamental
component criterion. This is why choosing the basis bottom-up
matters.

Under the two exclusions the fundamental graphs of all minors
exclude a fixed induced path by the [triangle argument](WITNESS_CLOCK.md#4-why-excluding-a-fan-suffices).
They exclude a fixed induced half-graph by the [separated-square
and basis-switch argument](HALF_GRAPH.md#3-a-rank-test-on-separated-rectangles).
That argument starts from the half-graph itself and does not need
the infinite traceable graph theorem. The graph lemma now bounds
the height by a constant H. For binary matroids take h=3 since
S₃ has a U(2,4) minor.

## 3. From height to optimisation

One proof is immediate from [packing depth](../cuts/PACKING_DEPTH.md).
Every level-j obstruction there has height at least j+1. Use no
edits and the one-block partition in its definition. The packing
has at least two summands, so take any two as children. Induct.
Consequently the bound there gives expected O(n(1+H)²) comparisons.

Here is also a direct route for constant H. Induct on H using
[the direct-sum transfer](../general/SEAL.md#6-excluding-a-direct-sum), with
a height threshold in place of a named forbidden minor. Handle
connected components separately and singletons for free. On a
connected call of height at most H start from the true optimal
basis in the analysis. Insert outsiders in increasing weight order,
joining their remaining basis neighbours. Close a component as
soon as it has at least two labels and its projected matroid has
height H. The projection contracts all basis labels outside and
deletes the other outside labels. Remove that component and mark
the outsider as trigger. Remaining components are terminal.

Every terminal component and every component left by deleting
a trigger inside its block is a singleton or has smaller height.
Indeed each such component was present immediately before closure
or at termination. All crossing arcs point forward, from a winner
in a closed block to an outsider processed after its trigger.
Two closed blocks without a direct edge between them would give
a direct-sum minor of two connected height-H matroids, impossible.
So the crossing edges themselves specify the entire closed-block
order. They do so even if the weights are unknown.

As in [SEAL §§2–4](../general/SEAL.md#2-send-the-partition-in-linear-bits-without-its-order),
a linear number of bits describes the true basis, the spanning
forest degrees that recover the blocks, the trigger mask and
the set of trigger ranks. The closed-block order assigns those
ranks. The [price search](PRICE_CHAIN.md) thus costs O(bn)
deterministic comparisons and certifies all crossings outside
a cover of at most 21n/b labels. Exhaustively choose any eligible
plan and cover this small with certified crossings, checking the
smaller-height conditions on the projections. The true plan proves
existence. The algorithm does not receive it.

Solve each projected block exactly. Delete its trigger if present,
solve the resulting components by induction and reinsert the trigger
by a scan of its fundamental circuit, dropping the dearest element.
The trigger was outside the reference basis so deletion preserves
rank. These calls have total size at most n. By [improving cuts](../exchanges/IMPROVING_CUTS.md)
the union misses at most 21n/b true winners. A large fixed b gives
at most n/96 misses, uniformly on the entire minor- and dual-closed
height class. [Prediction and repair](../repair/PREDICT.md) gives exact
expected linear comparisons at height H. This version only claims
a constant depending on H.

The result concerns weight comparisons alone. Neither the size of
the Ramsey bound nor the exhaustive plan search is practical.
Arbitrary matroids still permit unbounded binary trees, for example
on a long induced path one can keep splitting into two subpaths
separated by a discarded vertex.

## What Lean checks

[ChainThinning.lean](../../LinearMatroid/ChainThinning.lean) proves a
uniform finite bound for simultaneously thinning any finite list of
Boolean tests on chains. It combines the two inductions by keeping
separate desired heights for the two colours. The bound is independent
of the node type, order and tests.

[PackingComb.lean](../../LinearMatroid/PackingComb.lean), theorem
`hierarchy`, proves the graph lemma using a diameter bound in every
connected induced subgraph and exclusion of a half-graph. The input
regions are nonempty and connected, nested along strict ancestry
and disjoint and anticomplete on incomparable branches. The proof
constructs the padded paths, extracts the spine and side branches,
and verifies both the distance and the staggered half-graph
arguments. In a bipartite graph the cross-edge pattern it returns
is automatically induced. The diameter hypothesis follows from
induced path exclusion by taking a shortest path.

The matroid lift, exclusion arguments and composition of the
comparison algorithm are written proofs. The earlier Lean results
for [packing depth](../cuts/PACKING_DEPTH.md#scope-of-verification) and
[closing components](../general/SEAL.md#what-has-been-checked) check parts
of the algorithmic transfer. There is no end-to-end Lean theorem
for the expected comparison bound here.
