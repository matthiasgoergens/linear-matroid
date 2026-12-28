# Keeping a prescribed direct sum connected

Suppose a connected matroid M has a minor on specified labels equal
to the direct sum of t nonempty connected matroids N₁,…,Nₜ. How
many extra elements do we have to keep if we want a connected minor
from which we can still recover **that same labelled sum**?

**Theorem.** At most 2t−2, for t ≥ 1. This is sharp even for binary
matroids with every Nᵢ a parallel pair. No fan exclusion is needed.

For example two prescribed pieces can always be joined with at most
two extra labels. The proof works simultaneously for all t pieces.
Joining them one at a time would require care since a connector chosen
for one pair might destroy the other prescribed minors.

## The shortest witness

Choose a smallest connected minor K still admitting the prescribed
sum. Call its extra elements connectors. Lift a basis of the sum to
a basis B of K as in [binary packing](../prices/BINARY_PACKING.md#2-lift-the-whole-tree-through-minors).
Projecting means contracting discarded basis elements and deleting
discarded nonbasis elements. In the lift this recovers exactly the
sum. Indeed after contracting a basis of the original contraction set,
the extra basis elements used to extend the prescribed basis are
independent over all retained labels, so contracting them costs no
rank there.

Use the bipartite fundamental graph G of B. Edges are successful
single exchanges. Projection induces the graph on the surviving
vertices. The connected components of a fundamental graph are the
matroid components, since the fundamental circuits connect each
graph component and its basis rows span it, giving additive ranks.
Hence G is connected and removing all connectors gives the t cores.
Every connector is a cut vertex. Otherwise projecting it away gives
a smaller connected witness.

**Key claim. Every connector has a neighbour in a core.** Suppose
one has none. Choose any incident edge, naming its basis end a and
its other end b. Both endpoints are connectors. Exchange a for b
and project both away, i.e. contract b and delete a. We check the
two requirements separately.

*The prescribed sum survives.* First project all other connectors
in the original orientation, which commutes with the operations on
a,b. One endpoint now has degree one. If it is b, the fundamental
circuit of b is {a,b}, so contracting either and deleting the other
gives the same ranks on every subset. If it is a, use the dual
argument with the fundamental cocircuit. This check matters because
a fundamental graph need not determine a nonbinary matroid.

*Connectivity survives.* Write X for the neighbours of a other than
b and Y for the neighbours of b other than a. Among surviving vertices
only X by Y edges can change. Every missing edge there appears,
though present edges might disappear. To see the rule, for a surviving
row y and column x contract B minus {a,y}. In this rank-two calculation
ay and by are bases. The old and new entries at y,x test whether ax
and bx respectively are bases. If ab fails, a and b are parallel.
If xy fails, x is a loop or parallel to y. Either way the entry is
unchanged. Otherwise, if ax fails then x is parallel to a and bx
succeeds.

Since a is a cut vertex, some u in X lies outside the component
of b in G−a. It misses all of Y. Similarly some v in Y misses all
of X. The new graph therefore contains both stars u–Y and v–X,
sharing the edge uv. Every component of G−{a,b} touched X or Y.
Every lost edge has both ends in the connected union of the stars,
so all surviving vertices are connected. This contradicts minimality
and proves the claim.

## Count the connectors

Collapse each core in G to one terminal. Take a maximal forest of
connector–terminal edges and extend it to a spanning tree. Every
connector is incident with a terminal in this tree by maximality.
It is still a cut vertex in the collapsed graph, since no connected
core crosses the cut. Thus it cannot be a leaf of the tree.

Root at a terminal. Every connector has a child. If this child is
a connector, its parent is not a terminal, so it has a terminal child
of its own. Thus every connector is the parent or grandparent of
some nonroot terminal. There are only 2(t−1) such positions.

## Equality

Take a path

    z₁ — a₁ — b₁ — z₂ — a₂ — b₂ — z₃ — … — zₜ

and attach one private leaf to each zᵢ. Realise the tree as a binary
fundamental graph by using one colour class as identity columns and
the other as neighbourhood vectors. Prescribe each zᵢ and its leaf
as a parallel pair. Projecting all the a's and b's gives this sum.

In any smaller witness lift the original choice of one basis label
per pair first to the witness and then to the whole matroid. This
basis agrees on every core label with the original basis. Its changes
therefore exchange subsets of connector rows for connector columns.
The submatrix on the exchanged rows and columns must be nonsingular,
and the connector submatrix is a permutation matrix. Hence changes
can only pivot whole aᵢ,bᵢ pairs. Each such pivot adds the edge
zᵢ–zᵢ₊₁ between cores. Pivots on distinct pairs do not interfere
since no connector of one pair touches a connector of another.
These edges would survive projection to the prescribed sum, which
is impossible. Thus the lifted basis is the original one. Omitting
even one connector now disconnects the induced graph between cores.

## Consequence for comparisons

Fix connected N₁,…,Nₜ and form the **finite** list of connected
matroids on at most

    Σ |Nᵢ| + 2t − 2

elements having their direct sum as a minor, up to isomorphism.
For a minor-closed class excluding this list, expected linear
comparisons on each subclass excluding Nᵢ separately suffice for
expected linear comparisons on the entire class. Indeed every
connected member excludes the direct sum by the theorem. Apply
[the direct-sum reduction](../general/SEAL.md#6-excluding-a-direct-sum) to the
subclass excluding that sum, then solve original components separately.
The original class may contain arbitrarily many disjoint copies
of the sum.

A version without fixed Nᵢ clarifies the obstacle to a general bound.
Fix A ≥ 1. Call a connected matroid expensive if no exact comparison
algorithm costs at most A times its size in worst-input expectation.
This is a structural test in the free-computation model for rational A.
On finite strict orders one can enumerate reduced deterministic trees
(no repeated tests on a path) and optimise a distribution over them
by a finite linear program. Ties can be resolved by label.

If a minor-closed class has no uniform expected linear bound then,
for **every** A and t ≥ 2, it contains a connected witness with at
most 2t−2 connectors over t simultaneously expensive cores. Otherwise
no connected member contains a direct sum of t expensive cores.
In the [same sealing proof](../general/SEAL.md#6-excluding-a-direct-sum) close a
component when it contains an expensive connected minor. An antichain
of t closed blocks would give the forbidden sum. All untriggered
components are cheap, including those immediately before the last
insertion into a triggered block. Thus the proof gives a uniform
linear bound depending on A and t, a contradiction.

[The product lower bound](CORE_PRODUCT.md) shows that the witness
itself inherits the sum of the core costs plus at least one comparison
per connector and per join. We can force exponentially many equally
sized minimal obstructions and match this lower bound to within
linear overhead. This still leaves the ambient instance open.

[Connectors.lean](../../LinearMatroid/Connectors.lean) checks parallel
substitution and the pivot rule from rank axioms, preservation of
connectivity given the two private neighbours and the edge rule,
and the count given the rooted tree conditions. Basis lifting, the
minimality argument, construction of the tree, sharpness and the
algorithmic reduction are written proofs.
