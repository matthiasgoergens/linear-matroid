# Close whole cells to exploit a hidden interval partition

Imagine an assistant who knows the weights and can put k−1 dividers
anywhere in the sorted input. Count the labels that end up in easy
components of the resulting matroid slices. Can we get a comparable
number of membership decisions **without finding any of the dividers**?

Yes, allowing a few mistakes. The smaller problems we need to solve
have size **log k** or belong to the easy class. The argument combines
[component closing](SEAL.md) with [nomination](STAR_GAPS.md). In
particular it does not require a short description of the partition,
a prior on orders, or a pivot search.

## Result

Use a strict cheap-first order on n labels. Let F be a known minor-closed
family containing singletons, with exact expected comparison rate A per
label. Write R(s) for the general worst-input Las Vegas comparison rate
through size s. Structural work is free. Fix 1 ≤ k ≤ n and put
a = max(1, ceil(log₂ k)).

For a partition into at most k consecutive cells, contract all earlier
cells and restrict to the current cell. Count each label in a connected
component of this slice that belongs to F or has size at most a. Let h be the **maximum** count
over partitions. Different orders on the same matroid may have completely
different witnesses.

**Theorem.** For any integer b ≥ 1 an algorithm using expected

    O(n (b + A + R(a)))

comparisons returns q distinct guesses in a single polarity, with e
errors. On every order, up to the zero-probability failure of the
exact subroutines to terminate,

    q ≥ h/2 − n/b,          e ≤ n/b.                           (1)

The guesses need not be among the h labels counted. No promise on h
is needed and the same algorithm works when h is tiny. Both directions
together give score q − 12e ≥ h/2 − 13n/b in the
[stopping game](../prediction/STOP_GAME.md).

For example, take F to be the laminar matroids. One can also allow
their duals by separate solvers. With just singleton components, any
label whose [threshold interval](../pivots/PIVOT_ESCAPE.md) straddles
a divider counts. Indeed its entire cell sees a constant span test
at that label, making it a loop or coloop. Isolating p pivot labels
uses at most 2p+1 cells and catches even endpoint hits.

## A stronger graph promise

We can start after any comparison transcript P. Fix the true basis G.
Use the bipartite graph of exchanges from winners to outsiders.
Erase arrows already proved forward by P. We may first select any
subset X of the winners and ignore the other winners, retaining **all**
outsiders. Consider only the remaining graph.

Assign the vertices to k cells with nondecreasing boundary ranks
0 = d₀ ≤ d₁ ≤ ⋯ ≤ dₖ = n. On every arrow x → y require i(x) ≤ i(y)
for the zero-based cell indices. On arrows with distinct cells require

    rank(x) ≤ d_{i(x)+1},           d_{i(y)} < rank(y).         (2)

These are positions in the weight order. Actual consecutive cells
always work. Even an assignment that is not a weight partition works
if it satisfies these inequalities.

Require every connected component induced within a cell to have its
**projection** in F. Projection onto U means contracting G outside U
and deleting all remaining exterior labels. In fact we can also
allow components of size ≤ a. The one-sided conclusion is q ≥ |X|−n/b
winning guesses with at most n/b errors. Maximise |X| in hindsight.

For the opening theorem select just the winners in the easy components.
Within each actual cell the full exchange graph is the fundamental
graph of its slice at the local greedy basis. Earlier winners span
the earlier cells and later winners add full rank over the whole
prefix. Hence projection onto any cell component gives precisely
that summand. Removing unwanted winners and erasing proved arrows
leaves subcomponents of easy components, or isolated outsiders.
The former project to minors, even when some erased edges reappear
in the actual projection. Apply the same construction in the reversed
dual with the dual family to count the easy losers. Retain the larger
public output. The two witnesses need not agree.

## 1. A price menu of linear bit length

For analysis only, insert the vertices **one entire cell at a time**
in the remaining graph, adding all induced edges on present vertices.
At each cell end close and remove every connected component of size
greater than a. Call the cell of closure its date. After the last
step take each remaining component as a terminal block.

In each closed block mark the vertices that arrived on its date as
fresh. The rest are old. Split the old and fresh sides separately
into connected components. These are the final pieces of that block.
A terminal block is itself a piece.

* Every old piece has size at most a. It was present at the previous
  cell end. Terminal pieces also have size at most a.
* Every fresh piece is a whole component within one cell. All of
  that cell arrived simultaneously, so none of the component can
  have disappeared before the block was formed.
* An arrow crossing blocks must go from a closed block to a vertex
  arriving **strictly after** its date. Otherwise the endpoints
  would have been together when the first one was removed. Within
  a block an arrow crossing pieces must go from old to fresh.

For a closed winner x in a block of date j give it price dⱼ if
old, d_{j+1} if fresh. Terminal winners have no outgoing crossing
and can use zero. Give outsider y the maximum price among winners
sending it arrows from other pieces, default zero. Every arrow
across pieces now satisfies

    rank(x) ≤ price(x) ≤ price(y) < rank(y).                   (3)

Indeed an old source arrived by cell j−1 and the target arrived
in cell j or later. A fresh source requires a target strictly
after j. Apply (2) to each source and take the maximum. Charging
every source at the end of its closing cell would fail for an
old-to-fresh arrow.

**Encoding.** Send G and X by masks. The decoder now knows the
remaining graph. Send the degrees of a spanning tree per block
in unary, using O(n) bits in total. Decode by any acyclic
realisation in this graph. All crossing arrows point forward in
block order, breaking simultaneous ties arbitrarily. On any true
block prefix the two shore degree sums agree. Hence no decoded
edge can leave the prefix. The edge count forces connectivity
inside every block, recovering their vertex sets without their
order. This is the [forest argument](SEAL.md#2-send-the-partition-in-linear-bits).

Send the fresh mask. The blocks larger than a are precisely the
closed ones. In public block order give each such block its date
in a bits. This costs at most n bits, regardless of the number of
vertices arriving on that date. Send the nondecreasing boundary
ranks by unary differences in O(n+k) bits. The decoder can now
compute the pieces and prices. **No cell index for an individual
old vertex was transmitted.**

Enumerate the resulting menu of at most 2^O(n) vectors. Use
[price search](../prices/PRICE_CHAIN.md#3-probe-the-final-chain-once)
with depth a sufficiently large constant times b. In O(bn)
deterministic comparisons this certifies all interpiece arrows
of the true witness except those incident to at most n/b vertices.
Only the edgewise inequalities (3) enter that guarantee.

## 2. Find a public family of disjoint small or easy problems

Search without comparisons for a basis B, at most n/b suspended
outsiders Z, disjoint nonempty groups U of basis labels and
pairwise disjoint lists L(U) of nonsuspended outsiders. Require

* whenever x in U exchanges with a nonsuspended y outside B
  and x < y is not certified, put y in L(U),
* the projection at B onto U ∪ L(U) is in F or has size ≤ a.

Maximise the total group size. For the true witness use B = G,
suspend exceptional outsiders and omit exceptional winners from X.
Use one group per piece with retained winners, listing all its
nonsuspended outsiders. All missing arrows between pieces are
already certified. The projections are minors of the piece
projections. Thus the maximum is at least |X|−n/b.

Solve the public projections exactly. Each has rank |U|, and they
use disjoint ground sets of total size at most n. Report all their
winners. These are **all winners in M with Z deleted**. Indeed at
a local winner's rank test we contracted the other basis rows.
Every omitted cheaper nonsuspended outsider is spanned by those
rows and cheaper rows of U, by its fundamental circuit and the
first public requirement. Restoring such outsiders preserves the
rank gain. Undoing the contractions can only help that gain.
This is the [nomination lemma](STAR_GAPS.md#predicting-from-lists-of-competitors).
Restoring Z costs at most |Z| winners since the original basis B
still spans and every surviving original winner won after deletion.
This proves (1). Nothing requires B to be optimal in any completion.

## 3. Consequences for the general problem

On the [local record](../prediction/LOCAL_RECORD.md) let r be the
reciprocal comparison price, comparable to the worst rate through
the size ceiling. Even after expected P preliminary comparisons,
the **expected maximum** count under the stronger graph promise in
either polarity satisfies

    E h ≤ O(n/b + (P + n(b + A + R(a)))/r).                   (4)

Indeed the record charges 0.1735 E q ≤ E cost/r + 2.001 E e.
Here h may count the sum of the two separately maximised shore
sizes. It can even use the larger of these sums over any fixed
finite collection of easy classes, by running all the tests.

Take b = ceil(√r), P = O(n), A bounded. By the
[general bound](FUTURE_TREES.md), when log* k ≤ √r the right
side is O(n log₂(2r)/√r). Thus if rates diverge, even a **tower**
of hindsight cuts of height floor(√r) can expose only o(n) labels
in easy components. The earlier [pivot result](../pivots/PIVOT_ESCAPE.md)
has a sharper O(n/r) exceptional count at smaller scales and
actually locates most labels. Here the operative comparison
guarantee is membership prediction alone.

Conversely, finding a fixed δ > 0 and a uniform linear-cost
preparation on every required minor with E h ≥ δn and bounded
A+R(a) would give exact expected linear comparisons. Choose b
large enough that the output has positive linear expected score,
then use the [stopping game](../prediction/STOP_GAME.md). We have
not proved such a preparation exists. Taking k=n always works for
the graph promise but puts R(ceil(log₂ n)) back into the cost.

## Checks

[Lean](../../LinearMatroid/CellClosing.lean) verifies the crossing
alternatives from the co-presence invariant, the two price cases,
the outsider maximum, date budget and combined score. See also
[forest decoding](../../LinearMatroid/SealForest.lean) and
[restoring omitted outsiders](../../LinearMatroid/StarGaps.lean).
The algorithmic composition and probabilistic consequences are
written proofs. The [graph checker](../../scripts/check_cell_closing.py)
exhausts forward bipartite graphs and consecutive cell assignments
through five labels and checks larger random cases.
