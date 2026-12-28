# Common prices on connected groups of exchange pairs

On any minor-closed class excluding one fan and one nested staircase,
**every matching of exchanges at the optimum splits into constantly
many colours**. Within each colour, contract the matched edges and
forget directions. In every connected component a single price
separates all its winners from all its losers. The bound depends
only on the exclusions. For binary matroids excluding one fan suffices.

This strengthens the [bounded witness theorem](HALF_GRAPH.md).
The consequence for comparisons is deterministic linear preparation
leaving only strictly nested exchanges outside an arbitrarily small
exceptional set. No bounded wire representation, sparsity, or
hypothesis on the weight order is needed. The proof bypasses the
[changing masks issue](CAP_WINDOWS.md) altogether.

## The graph statement

Index the matched pairs by i. Write E(i,j) for an edge from the
winner of i to the loser of j, so E(i,i) always holds. More
generally take any such reflexive relation and closed intervals
[Lᵢ,Uᵢ] satisfying

    E(i,j) implies Lᵢ ≤ Uⱼ.

Actual ranks of the winner and loser work. Join distinct i,j in
an undirected graph G if either direction holds. For X a subset
of indices let c(X) be the fewest colours so that in each
monochromatic connected component of G[X] the intervals have a
common point. Equivalently each vertex chooses a price in its own
interval and adjacent vertices of the same colour must agree.
There is no constraint between colours. The cost is subadditive
on covers and equals the maximum over connected components.

A test asks either E(i,j) or E(j,i) about the unknown i, with j
fixed. A full binary tree of height k can ask a different test at
each internal node. Say X realises the tree if **every** answer
path has a witness in X. Height zero just asks that X be nonempty.

**Theorem.** Suppose G has no induced path of p edges and X
realises no such tree of height k. Then c(X) ≤ Bₖ where

    B₀ = 0,     Bₖ₊₁ = 2(Bₖ + 1) + 2p Bₖ.

### Two cheap sets and a remainder

Induct on k. For the step write q = Bₖ and suppose X does not
realise height k+1. For each test one side has cost at most q.
Indeed if both sides realise height k, graft their trees below
the test.

Call j in X heavy on the incoming side if its in-neighbours in X
realise height k. Thus its non-neighbours in that direction cost
at most q. Among incoming-heavy vertices take one with **least U**.
Every incoming-heavy i pointing to this j satisfies

    Lᵢ ≤ Uⱼ ≤ Uᵢ.

So one price serves them all, and the entire incoming-heavy set
costs at most q+1. For outgoing-heavy vertices take the **greatest L**
and use the reversed inequalities. Empty heavy sets cost nothing.

In the remainder R, the closed neighbourhood of every vertex
costs at most 2q, since both halves fail to realise height k.
The diagonal of E includes the vertex itself.

### The induced path argument

Here is the version of the Gyárfás path argument we need. If
closed neighbourhoods cost at most a, a connected piece costing
more than pa gives an induced path of p edges. Start at any vertex
of the piece. At each step keep a connected set C touching the
current endpoint v and avoiding the closed neighbourhoods of all
earlier path vertices. Initially C is the whole piece.

Remove the closed neighbourhood of v from C. A component D of
maximum remaining cost loses at most a from c(C). When a step is
needed this leaves positive cost. Since C is connected and meets
the removed neighbourhood, some vertex b in the removed part
touches D. It cannot be v since D avoids v's neighbours. Append b
and continue with D. The exclusions ensure no chords. Starting
with more than pa pays for all p steps, a contradiction.

Apply this with a = 2q to the most expensive component of R.
Adding the two heavy sets gives the recurrence.

## Why the parameters are bounded

In the original bipartite graph an induced path of p edges in G
lifts to an induced path of at least p edges. Restrict to the pairs
on the path and take a shortest path between the end pairs. Each
pair is connected internally and no edge skips a pair. Thus
[fan exclusion](WITNESS_CLOCK.md#4-why-excluding-a-fan-suffices)
bounds p uniformly.

The [half-graph extraction](HALF_GRAPH.md#3-a-rank-test-on-separated-rectangles)
bounds the size of induced bipartite half-graphs under the two
minor exclusions. Use the special-tree theorem in
[Malliaris and Shelah, Notes on the stable regularity lemma, p. 418](https://shelah.logic.at/files/217705/notes_on_the_stable_regularity_lemma.pdf#page=4).
It bounds the height of a realised tree of adjacency tests in a
graph excluding long half-graphs. In a bipartite graph any long
half-graph in the strict order convention gives our bipartite
pattern by dropping unused ends and shifting the diagonal. The
nonisolated pattern is connected, so the sides are forced.

In particular, trees using only incoming tests have bounded height
by using winners as witnesses and losers as tests. Likewise for
outgoing tests. If the two maximum heights on a nonempty set are
r and s, mixed trees have height at most r+s. At an incoming root
one child must have strictly smaller incoming height, by grafting,
and outgoing height cannot increase. Use the other argument at an
outgoing root. Descend through these children. This proves the
claim even though successive tests can change direction adaptively.

## Comparison consequence

Fix K ≥ 1 and ε > 0. Spend O(n(1 + log₂(K+2))/ε) comparisons
with constants depending on the class. Use the deterministic
[forecast chain](FORECAST_CHAIN.md) in any fixed processing order.
For every true basis graph there is a set of at most εn labels
outside which every exchange is proved by the comparisons or
both ends are omitted and the later bracket is strictly internal
to the earlier one with less than 1/K of its rank count.

Here are the details. Take any matching of mutual nonnested omitted
exchanges in hindsight. Apply the theorem to the actual rank
intervals. Send the basis mask and a colour or blank per label.
The decoder knows the connected components of the induced
bipartite graph in each colour **without knowing the matching**.
Each component has a price in every bracket, since both brackets
of each pair contain both actual ranks.

Use the [common price decoder](PRICE_CONTACTS.md#the-chronological-code).
Maintain the intersection of earlier brackets per component,
initially the whole rank range. At each later endpoint its bracket
meets that intersection. It cannot be strictly inside it and
smaller by a factor greater than K, since that would also hold
relative to its partner. So predict an endpoint or one of the K
piece starts of the intersection, sending the index. One mark bit
per label suffices to select these steps. Including the chain rank
code costs O(n(1 + log₂(Bₖ+1) + log₂(K+2))) bits. The forecast
bound with tolerance ε/4 limits every such matching to εn/4 pairs.

Take the endpoints of a maximal matching as a cover, costing at
most εn/2 labels. Use the [mutual sweep](MUTUAL_BRACKET.md) on
the nonnested omitted edges outside this mask with zero passes,
and the [chain-incident searches](FORECAST_CHAIN.md#applying-the-mechanism),
each with tolerance ε/4. These do not require knowing the mask.
This proves the asserted preparation. Structural work is free.

The remaining nested pairs may even be isolated edges in their
colours. A common price does not predict a tiny second interval
inside a wide first one. We have not obtained linear optimisation
on the whole class from this argument.

## Verification boundary

[StableContacts.lean](../../LinearMatroid/StableContacts.lean) proves
`colouring` for arbitrary finite reflexive relations with the stated
interval inequality, path and test-tree bounds. It constructs the
colour cost from colour and price functions, proves the connected
component reduction, and verifies both the path argument and the
recurrence. The hypotheses use recursive path and tree predicates.
The transfer from excluded minors, the external special-tree theorem
and the comparison application above are written arguments.
