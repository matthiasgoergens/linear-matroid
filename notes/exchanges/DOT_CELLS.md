# One matching inside two exchange partitions

[Crossing rectangles](CROSSING_PAIRS.md) disprove linear robust
matching loss. Removing k labels can destroy Ω(k log k / log log k)
pairs even with two optimal bases and two surviving perfect matchings.

[Three modes per row](THIRD_MODE.md) give loss at most 7k after k
exceptions under interval separation, with arbitrary group overlap.

[Repair after contraction](../structure/QUOTIENT_PATHS.md) bounds rematching loss
by the cells visited by alternating paths when the occupied cells
form a forest, with an extension to sparse cycles.

[Where new exchanges can appear](TWO_HOP.md) locates both
endpoints within two directed steps of a small set in the old
graphs. This gives linear matching loss for bounded full degrees
and bounded surviving component size on one side.

[Broken dots form decreasing subsequences](DOT_LAYERS.md).
Removing Z can disconnect at most λ(Z) pairs from any increasing
sequence of canonical dots across both graphs combined. Lean checks
the rank and connectivity argument.

[A binary interval construction](INTERVAL_FACTOR.md) shows the
logarithm is necessary if one basis is only checked on the paired
edges. The crossing construction above handles two true optima.

[Charging broken pairs to ranks](PAIR_BUDGET.md) bounds the loss
after k deletions by O(k log(1+k)) for arbitrary orders when one
surviving reversed graph has maximum degree one. The bound is
independent of the promotion height.

[Promoting batches](BATCH_CELLS.md) gives a robust matching for
two arbitrary orders with loss at most 3kL after k deletions.
L is a dependency height bounded by the number of winner runs on
the disagreement set. Lean checks the coin argument.

[Robust disagreement matching](ROBUST_CELLS.md) tolerates k deleted
vertices at a cost of at most 3k pairs when one order puts its basis
first. A shared random cut also handles arbitrary low-connectivity
partitions. Lean checks the sampling argument.

Let P and Q be strict orders on the same finite matroid, with greedy
minimum bases G and H. Draw the fundamental exchange graph at G, keeping
**only exchanges whose comparison reverses in Q**. Call the resulting
undirected graph F(P,Q). Thus its edges are b,z with

    b ∈ G, z ∉ G, G−b+z a basis, z before b in Q.

Optimality already puts b before z in P. Draw F(Q,P) independently at H.
The two graphs can have quite different edges.

**Theorem.** There is a perfect matching from G−H to H−G such that
each matched pair x,y

* reverses order (x before y in P and y before x in Q),
* is joined by a walk in F(P,Q), and
* is joined by a walk in F(Q,P).

In fact the [canonical dot matching](INVERSION_MATCH.md) works. Thus
each intersection of a component of the first graph with a component
of the second contains equally many winners of the two bases. It even
admits an internal inversion matching. No base orderability is needed.

[Lean proof](../../LinearMatroid/DotCells.lean), theorem `matchWalks`.
The inputs are the rank axioms, two orders with bounded injective
positions, a list covering the ground set, and a first-only winner.
The proof constructs the fundamental supports and proves both walks
and uniqueness in both directions for the canonical pairing. The
reverse instance gives surjectivity.

## Why the same pairs work on both sides

For a dot x → y let A be the union of the strict P-prefix before x
and strict Q-prefix before y. In rank notation, x increases rank over
A but no longer does so after adding y. This condition is symmetric
under transposing x,y and P,Q. In the contraction by A they are
parallel nonloops (possibly identical).

Here is the key observation. Contract just the G elements of A first.
The remaining basis is G−A. To form A we must still contract some
outsiders. Those in the P-prefix are already spanned by its winners.
For every remaining outsider z in A, each surviving fundamental
neighbour b satisfies

    Q(z) < Q(y) ≤ Q(b).

So z and its entire surviving support lie in **one** component of
F(P,Q). This is also true of y itself if it is an outsider, since
then equality Q(y) = Q(b) is impossible. Basis elements use themselves
as support.

Restrict attention to G ∪ A ∪ {y} after that initial contraction.
Fundamental supports shrink by removing the contracted basis elements.
Hence this restriction is a direct sum across the F(P,Q) components.
Indeed each part is spanned by its own remaining basis elements, so
the part ranks add to the full rank. Contracting the rest of A
preserves that separation. Parallel nonloops x,y must be in the same
part. This proves the claim for a dot. Transpose it for the other graph,
then concatenate along dot paths. The argument permits common winners
as intermediate labels.

The Lean proof uses a two-colour cut in place of direct sums. If U,V
are the two colours of G with G ∩ A included on both sides, adding A
to both sides gives

    r(A ∪ U) + r(A ∪ V) ≤ r(A) + r(G).

Initially use inclusion-exclusion inside G. Each added label is already
spanned on at least one side and contributes at most its marginal over
the common part on the other. Diminishing returns now prevents adding
y on one side from killing the marginal of x on the other.

## Consequence for comparison algorithms

For any transcript, and each possible true order P, form the graph
of **all unresolved fundamental exchanges at G(P)**. Its components
depend on P, but need no knowledge of Q. For any two completions P,Q
the theorem applies to these larger graphs since certified comparisons
cannot reverse. In particular a label isolated in the intersection of
its two cells cannot change membership, even if neither cell is small.

Here is one sufficient condition for the general conjecture. On every
minor with m labels (also allowing duals), suppose expected O(m)
comparisons can make the expected number of labels in components larger
than some absolute a at most m/1000, on every input. Then **exact
optimisation costs expected linear comparisons**. Make large components
into singletons and except all their members. Apply
[the adaptive rounds](../adaptive-tests/ADAPTIVE_BALLS.md#2-learn-the-overlap-of-two-hidden-partitions)
with this fixed partition for each world. Every matched pair is internal
in both worlds except at most the sum of their exceptional counts.
The expected misses under any prior are at most
2m/1000 + 3δm/2, with δ = 1/100000. The same finite minimax argument
and [fresh repair](../repair/PREDICT.md) apply. More generally the local overhead
after preparation is O(m log³(2+a)), so polynomial growth of a in the
original-to-live size ratio is affordable as in the adaptive proof.

**Two limits.** This does not immediately upgrade the sparse network
proof to arbitrary submodular tables. There the graph used in preparation
keeps only short routes. Also that preparation bounds components *after*
deleting a small exceptional set. The walks above may need long edges
or pass through exceptional vertices, even for nonexceptional endpoints.
There is no congestion bound in the proof. For the earlier symmetric
exchange application each matched pair itself is an edge on both sides,
so charging its endpoints suffices.

## Two hubs can spoil every canonical pair

This caveat is necessary even for graphic matroids. Let k ≥ 2. Join
vertices u and v by two parallel edges b₀,x₀. For i = 1,...,k add a
vertex wᵢ with edges bᵢ = uwᵢ and xᵢ = vwᵢ. Use these orders, with
the remaining labels in any order at the end:

    P starts b₁,b₂,...,bₖ,b₀
    Q starts xₖ,xₖ₋₁,...,x₁,x₀.

These prefixes are spanning trees G,H, so every fundamental exchange
reverses. At G, xᵢ for positive i can replace bᵢ or b₀, and x₀ can
replace only b₀. The description at H swaps the letters. Remove b₀
and x₀ from both graphs. Both now consist of precisely the k isolated
pairs {bᵢ,xᵢ}.

But the canonical dots are

    b₀ → xₖ,       bᵢ → xᵢ₋₁    (1 ≤ i ≤ k).

Indeed, in row bᵢ the earlier b labels connect u to w₁ through
wᵢ₋₁. The Q-prefix down to and including xᵢ connects v to wₖ
through wᵢ. These stars are disjoint. Adding xᵢ₋₁ joins them,
using the direct edge x₀ when i = 1. This is exactly when bᵢ first
ceases to increase rank. In row b₀ all leaves are already connected
to u, so the very first Q edge suffices. No concatenation is needed.

Thus **all k−1 canonical pairs avoiding the two hubs cross cells**
after the removal. In the original graphs every walk for each such
pair passes through b₀ on the G side and x₀ on the H side. No bound
on congestion independent of k can hold for this matching.

The alternative pairing bᵢ ↔ xᵢ for all i including zero works perfectly.
So the question is whether one can *choose* an inversion matching
losing only O(number of exceptions) pairs across the two refined
partitions, without assuming symmetric exchange. This example rules
out simply charging the canonical paths.

[Switching whole rows](HYBRID_CELLS.md) bounds loss after exceptions
when interval comparisons separate groups and each column meets a
bounded number of rows. Both groups may be arbitrarily large.
