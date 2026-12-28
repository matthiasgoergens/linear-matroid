# Matching reports that survive later contractions

Give a bipartite graph on L,R with two public matroids M,N of ranks
r,s on its shores. Each edge is switched on by a specified directed
comparison among n keys. Edges can share switches arbitrarily. A
matching must have independent endpoints on each shore.

**Theorem.** Find a subgraph of true edges preserving the maximum
size of an independent matching after **every** pair of contractions
on the shores. In each query remove the contracted vertices. The
expected comparison cost per order is

    O(n log₂(2 + D/n)),

where D = binom(r+s,r) − 1 in general, or D = rs for representations
over one field with free exact linear algebra. One can keep at most
D edges. For many problems on the same keys sum their D inside the
logarithm. Structural searches can be exponential.

For example take two uniform matroids of rank t, represented by
columns (1,i,…,i^(t−1)) over the rationals at distinct vertex IDs.
After deleting a left and b right vertices with a,b ≤ t we get the
ordinary matching number capped at min(t−a,t−b). Hence one linear
expected comparison batch suffices for all those queries at once
for t ≤ √n. We can also test all vertex covers with fewer than t
vertices on each shore. This works on any public graph of proposed
inequalities, including the improving exchanges of any given basis.

## Preserve the rectangles

Ask which rectangles (L − F) × (R − G) contain a true edge, where
F,G range over flats. Regard rectangles as coverage groups on the
directed cells. Close a set of cells by adding every cell whose
groups are already covered. This is a closure operator since the
added cells cover no new groups.

Suppose a subgraph hits all the same rectangles. Take a feasible
matching after contracting A,B. To replace an absent edge, let F be
the span of A and all other left endpoints, and G the span of B and
all other right endpoints. The old edge lies outside both flats.
Any subgraph edge in that rectangle works in its place, preserving
independence and avoiding all used endpoints and contracted vertices.
Iterate until all edges belong to the subgraph. This also preserves
extendibility by any specified number of edges after fixing some
external independent endpoint sets.

## The length bound

In a legal list of cells pick one edge per step in a newly hit
rectangle. Each chosen edge therefore has a witness F,G such that
it escapes both flats and every earlier edge meets at least one.
Let H(r,s) bound the length on shores of ranks at most r,s. Zero
rank on either side forces length zero. At the last edge partition
all earlier edges according to whether their left endpoint belongs
to its F. On the first subsequence the left rank drops by at least
one, and on the other the right rank drops by at least one. Earlier
witnesses still work under restriction by intersecting their flats
with the smaller shores. Consequently we can take

    H(r,s) = 1 + H(r−1,s) + H(r,s−1) = binom(r+s,r) − 1.

[Lean](../../LinearMatroid/RectangleSpan.lean) proves the recursive
bound in `RectangleSpan.height` with explicit monotonicity of ranks.
It only needs the witness masks to have positive marginal at the
new endpoints. The Pascal identity and algorithm are written proofs.

For represented matroids associate u ⊗ v to an edge with endpoint
columns u,v. For each witness take a linear form vanishing on the
left flat and nonzero on the new left endpoint, and similarly on
the right. Their tensor product kills all earlier edge tensors and
is nonzero on the new one. Thus the sequence is independent in
dimension rs.

Apply [closure spanning](CLOSURE_SPAN.md). Keep all edges switched
on by the returned true cells, then scan these edges retaining just
those hitting a new rectangle. The same length proof bounds this
final list. For multiple tasks intersect the closures. Assign each
legal step to one task where it is legal, giving the sum bound.
The rectangle hit bits and matching numbers are canonical reports
for the [posterior game](../general/POSTERIOR_GAME.md), even when
the particular surviving edges depend on random choices.

## What this says about a basis prediction

Take any reference basis B of a matroid K. Put the outsiders on the
left with K restricted to them and the basis on the right with the
dual restricted to B. Switch on each feasible exchange precisely
when the outsider is cheaper. The [inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
from B to the optimum G matches G − B to B − G. Its left endpoints
lie in G and the right endpoints in the complementary dual basis.
Thus the independent matching number upper bounds the number of
misses. Truncating both shore ranks to t gives the bound capped at t.

The same argument works separately for the two minor problems at
a cut in [exchange boundaries](../exchanges/EXCHANGE_BOUNDARY.md).
In each minor use its own reference and restrict the exchange graph
to external challengers against internal rows, using the dual for
the other direction. The sum of the two independent matching numbers
bounds the gap. This refines the ordinary matching bound there.

For a strict difference take a vector basis b₁,…,bₘ and m parallel
outsiders all equal to Σ bᵢ, cheaper than every row. The improving
graph is complete bipartite and has matching number m. Its left
rank is one. The refined bound and actual miss count are both one.

The bound can still overestimate misses. With basis b₁,b₂ and
outsiders x=b₁+b₂, y=b₂, take order x < b₁ < y < b₂.
Then x → b₁ and y → b₂ give an independent matching of size two
but greedy takes x,b₁. Preserving matching numbers alone does not
compute the optimum.
