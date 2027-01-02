# How much rank can a failed screen lose?

A failed [lift](PIVOT_CLAWS.md#lifting-the-screen-on-any-matroid)
reveals a winning column outside the projected problem. Even when
many columns touch the test rows, very few can be revealed this way.
We can bound their number with a single rank calculation, independent
of which tests are made or which bases the projections use.

## Local lemma

Minimise in strict price order with reference basis B, outsiders O,
true basis G and winning columns Y = G−B. Fix P ⊆ Y. Fix a pool W of
rows in B, each with exactly two cheaper exchange neighbours in P,
its key. No assumption on the changed graph is needed yet.

Work in the dual, maximising. Write r for rank after contracting
O−Y, so Y is a basis. Define

    Z = Y−P
    T = {p in P dearer than at least one row in W}
    L = W ∪ T
    Δ(P,W) = |Z| + r(L) − r(L ∪ Z) = r(L) − r_{/Z}(L).

**At most Δ distinct columns in Z can be returned by failed lifts**
over *all* submissions of subsets of W on their key endpoints in P.
In particular, when T is empty and projecting onto P preserves
the rank of W, no such failure is possible.

Indeed, take a submission W' with key endpoints Q. In the full dual
let D = A ∪ (O−Q), where A maximises on Q ∪ W' after contracting
O−Q. For a rejected row w in W'−A consider its fundamental circuit
at D. Each circuit member in A is dearer than w by exchange.

Even a circuit member p in P−Q must be dearer than w. Some row a
of the circuit touches p at the original reference. Otherwise O−p
spans every other circuit member and hence p, impossible. Now a is
w or dearer, and both its cheaper neighbours in P are in Q. Thus
p is dearer than a.

Suppose the circuit minimum is y in Z. Apart from contracted
coordinates, every other member belongs to L or is a dearer member
of Z. Scan Z from dearest to cheapest after contracting L. At y the
rank increment is zero. This same scan works simultaneously for
every submission. Exactly Δ increments are zero, proving the claim.
The scan is for analysis only.

## Consequence for overlapping screens

Assume as in [screen trees](SCREEN_TREE.md) that the improving
exchanges between B−G and G−B have maximum degree two. For d ≥ 1
consider pools as above with distinct keys. Require the simple
graph of keys on their endpoints to have more than 2d vertices
and remain connected after deletion of any at most d vertices.
Take the maximum δ(d) of Δ over these pools, all P and both
orientations, zero for an empty family.

**Theorem.** Given B, expected comparison cost is at most

    O(n (1 + log₂ d + min(h(d), δ(d)))),

where h is the [local triple bound](SCREEN_TREE.md#local-condition-on-one-input).
The same algorithm works for every d without knowing either bound.
Keep verification and fallback as there.

Make one change to the screen trees. Group **rows** by the pass
when they first serve as representatives in this orientation.
A replacement representative for the same key has its own birth
pass. At birth there is at most one representative per key, so
each graph is simple. Its edge labels are permanent. A row can
only serve with its original key since a third certified cheaper
contact retires it. There are still at most i+1 graphs in pass i
and at most n historical edges per orientation. All the traversal
and fork charges apply within each graph unchanged.

Follow one row down one chain of late failed submissions, starting
when the separator threshold is at least d. Take W to be **all**
historical edge labels at the first such node, and P the certified
columns at birth of its graph. This node qualifies by the splitting
rule. Every subsequent submission on the chain uses a subset of W
and just its key endpoints. Each failure returns a column outside
the current certified set, hence in Z, and certifies it immediately
for future passes. Thus the length is at most Δ(P,W). The inherited
frozen triples still give the h(d) bound. Sum the better bound over
the same O(n) chains as in the [fork argument](SCREEN_TREE.md#a-pair-can-switch-sides).

## A clique with no rank loss

Take the [binary path](CHANGED_PIVOTS.md#why-a-constant-number-of-rounds-is-too-much-to-expect)
with 4s basis rows and columns y_j = e_j + e_{j+1} (last column
just e_{4s}). Designate pairs p_i = y_{4i+1}, q_i = y_{4i+3}
for 0 ≤ i < s. Even positions are spacers. For every i < j add
a unit basis row z_ij with ones in the four columns of pairs i,j.
Price all columns before these extra rows and these before original
rows. Triangularity on the original rows gives G consisting of all
columns and extra rows. The changed graph remains a path.

The p_i support a clique. Taking disjoint index pairs and the triples
{p_i,p_j,q_i} gives h(d) ≥ floor(s/2) for every fixed d once s > 2d.
Yet **δ(2) = 0**. In reverse the possible keys lie on a path.
Forward, fix any P. Minimum degree at least three rules out every
spacer, since each occurs in at most two rows. This rules out every
original row edge. An extra row has two visible contacts precisely
when the numbers of visible columns in its two pairs are 2 and 0,
or 1 and 1. The first case gives an isolated edge in a simple graph,
since a fully visible pair can only have its own internal edge.

Thus every index used has one visible column. In dual basis Y the
vectors of the extra rows are the corresponding four-entry rows of
the original matrix. On W every omitted partner duplicates a visible
coordinate and all other omitted coordinates vanish. Projection
preserves rank and T is empty. This separates the bounds even though
the earlier algorithm might also run quickly on these inputs.

[Finite check](../../scripts/check_screen_defect.py) tests every
visibility pattern on the special columns for s = 5 through 8.
Including all spacers can only add path edges. Peeling vertices of
degree below three leaves a superset of every qualifying pool, and
injectivity on its span implies injectivity on every subpool.

[Lean](../../LinearMatroid/ScreenDefect.lean) checks the omitted
coordinate price implication, the rank increment given circuit
support and price facts, and the count by telescoping rank. The
circuit support argument, algorithm and infinite family are written
proofs. The degree promise and unbounded possible rank loss remain
obstacles to a general linear bound.

## Delaying coordinates gives a sharper bound

For each y in Z replace L by

    L(y) = {a in W dearer than y}
         ∪ {p in P with some a in W strictly between y and p, y cheaper}.

Scan Z from dearest to cheapest, counting a miss when y lies in the
span of L(y) and all earlier Z. Write φ(P,W) for the count. This is
one greedy scan with extra insertions. Insert each row at its price
and each P coordinate just before the first row cheaper than it, if
any. There is no need to find this order in the algorithm.

Every possible failed return y is a miss. All rows in its circuit
are dearer than y. For every P coordinate in that circuit the
rejected row w lies strictly between y and the coordinate, by the
omitted-coordinate argument above. Conversely every miss is a zero
increment in the static scan since L(y) ⊆ L. Consequently

    number of distinct possible failed returns ≤ φ(P,W) ≤ Δ(P,W).

The theorem holds with δ(d) replaced by the maximum of φ over the
same pools. This retains the cost of a single maximum along a chain,
even when the price intervals for successive failures differ.
The Lean results `filtered` and `sandwich` check the two inequalities
given the circuit facts, allowing arbitrary nested or non-nested
subsets of L for the second inequality.

### Quadratic rank loss, zero misses

Extend the clique example by continuing the bidiagonal path with
one new column per extra row. In the extra rows put a one in each
row's own new column only. Price the new columns *after* the extra
rows and *before* the original path rows. All old columns still
precede the extra rows. Triangularity still gives the same description
of the optimum. The extra incidences are inactive, so the argument
eliminating all path edges and all fully visible pairs still applies.

For P consisting of the p_i and W all extra rows, r(W) is now
binom(s,2) by the private coordinates. Projecting onto P leaves the
binary edge vectors of a clique, of rank s−1 (even parity, with
an independent star). Thus Δ = binom(s,2) − s + 1.

Nevertheless φ is zero for **every** qualifying pool at d = 2.
When a new column in Z is scanned, no row has appeared, so that
column is independent of its predecessors. When an old column in Z
is scanned, all new coordinates are available, either as earlier Z
or as delayed P. No old P coordinate has been inserted. Modulo the
new coordinates, projection onto the old visible coordinates is
injective on the row span as before. Thus no combination of rows
can supply the current column modulo earlier outside columns.
The reverse orientation still has no qualifying graph.
