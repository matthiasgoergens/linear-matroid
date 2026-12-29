# Move the competitors first

[Testing a proposal](../batches/BATCH_COVER.md#consequence-for-overlapping-blocks) replaces the hidden path condition by a cover of failed comparisons and a bound on the maximum independent batch gain.

[Restoring endpoints](BLOCK_OBSTRUCTION.md) can witness a vanishing
fraction of the errors even on disjoint parallel pairs. We can move
the competitors instead. Two rank increments bound the price on an
arbitrary matroid. When the price stays high, **many disjoint paths
of exchanges are necessary**. This gives an alternative to assuming
locality of the comparison graph in [the cell argument](BLOCK_CELLS.md).

Fix a transitive partial order P, the actual order w and a proxy
order q, both extending P. Write G,W for their greedy minimum bases
and D = W − G. A label belongs to at most d blocks, d ≥ 1. Given
an extension of P, predict winners by taking one cheap prefix per
block and accepting a label if it passes every incident cutoff.
Let e be the largest over extensions of the minimum Hamming error.
We use unrestricted extensions here. A bound only on nearby orders
does not justify this argument.

## Two ranks for one extension

A target x has a designated donor y in each block containing x,
with x strictly before y in P. Use distinct donors within each
block. Write T for the targets and Y for the union of their donors.
Assume Y ⊆ W. An ideal I contains all P-predecessors of its members.
First scan I in true order, then everything else in proxy order.
This is an extension of P. Write V for its winners. Define

    a(I,T) = r(I ∪ T) − r(I),
    b(I,Y) = r(I ∪ (W − Y)) − |W − Y|.

Then

    |T| ≤ |T ∩ I ∩ V| + a(I,T) + d b(I,Y) + d e.             (1)

In particular the first term vanishes for an ideal disjoint from T.
An ideal may be chosen in hindsight, separately for any subfamily
of targets. It need not be found by the predictor.

Indeed V outside I has r(M) − r(I) members, all in W since each
has only gained predecessors relative to q. At most a(I,T) of them
are targets by independence after contraction. At most b(I,Y)
donors are missing from this **suffix**. To see this, at most
r(I ∪ (W − Y)) − r(I) suffix winners can come from W − Y.
Subtract from the suffix size. This charges rank even when every
donor has a possible conflict.

Discard targets that win and targets with a missing donor. Each
remaining target is a loser before a winner in every incident block.
Either it passes all cutoffs, or one of those later winners fails
its cutoff too. One error pays for at most d such targets. This
proves (1). A target in no block always passes.

## Make every target lose

Now take T ⊆ D. For each x choose any set of strictly cheaper
labels spanning x in the true order, for instance the G members of
its fundamental circuit. Let Iₓ be their P-downset, including the
chosen labels. Take I to be the union of these ideals. Every target
loses, even when it occurs in another target's ideal. All of its
chosen blockers precede it in the new scan. Thus

    |T| ≤ d b(I,Y) + d e.                                     (2)

This accounts for a subtlety of the construction. Simply putting
a true loser into an ideal need not make it lose. Its old blockers
could have been omitted.

For the [multiscale example](BLOCK_OBSTRUCTION.md) with even B
take the first half of each X packet as targets and match to the
second half. Include the true chunk boundaries in P, which the
proxy also respects. The ideal is the corresponding first half of
the Z packets. There is no need to include any X label. Each Z in
the ideal is parallel to a member of W − Y, so b = 0. This produces
n/4 distinct witnesses in one extension on the original clocks.
It also works for the sparse rectangles. With additional individual
anchors one can drop pairs touching changed X clocks, losing o(n)
witnesses. Use the original X mates as the donors' complements in
W − Y whenever unchanged. Even for a dropped target its parallel
class is represented in W − Y, since it contains no retained donor.

## The path obstruction

Assume additionally that the proxy puts every member of Iₓ before
each of x's assigned donors. This holds if w(x) is below the proxy
timestamp of each donor and all timestamps are at most the true
positions. On the target set U draw an arrow x → z if for some
donor y of z there exists a label v in Iₓ with

    v outside the span of W − y.

Equivalently v = y or v can replace y in W. Then y is no later
than v in proxy order by optimality. In particular every donor
of x is strictly earlier in proxy order than this donor of z.
For the timestamp condition above we even have

    w(z) < timestamp(y) ≤ timestamp(v) ≤ w(v) < w(x).

Thus this graph is acyclic, even using just the maximum donor
position per vertex, with zero for vertices without donors and
positions starting at one. We need only its existence in the proof.
Every independent subset T has b(I,Y) = 0 in (2). Indeed the
intersection of the spans of W − y over y in Y is precisely the
span of W − Y. For an outsider this follows by inspecting its
fundamental circuit, and for members of W it is immediate.

Consequently every independent set has size at most d e. For every
integer k ≥ 1 a maximal family of vertex-disjoint directed paths
of k vertices covers **at least |U| − (k−1)d e targets**. In the
remaining graph the longest path ending at each vertex gives a
proper colouring with at most k−1 colours. This proof works for
every choice of the cheap spanning sets and the donor assignments.
The paths are disjoint on targets. The intermediate competitors
from different paths need not be distinct.

Under the timestamp condition there is also a rank certificate
along one path x₁ → … → xₖ.
Choose witnesses vᵢ and donors yᵢ₊₁ for its edges. Each vᵢ can
replace yᵢ₊₁ but lies in the span of W − yⱼ for 2 ≤ j ≤ i.
The triangular direction uses the displayed true positions:
vᵢ is earlier than every yⱼ with 2 ≤ j ≤ i, since
timestamp(yⱼ) > w(xⱼ) ≥ w(xᵢ) > w(vᵢ).
Thus the y's are distinct and replacing them by the v's keeps a
basis. Insert v's in reverse index order after removing the y's.
At step i all present elements lie in the span of W − yᵢ₊₁ and
vᵢ does not. In particular b on the path is at least k−1.

## Prediction consequence

Use the same piece subdivision and chunk markers as in
[the cell predictor](BLOCK_CELLS.md#making-the-proxy), **without
vertex deletion or a component hypothesis**. Include the consecutive
chunk comparisons in P. Ignore other auxiliary comparisons when
defining P. In each piece of D ordered by true weight,
assign each target the donor a positions later, where a bounds chunk
size. The two are in different chunks. Drop the last at most a
targets per piece, taking the union of exclusions over all pieces.
Retain the original assignments to the surviving targets, even
if a donor itself was dropped. This gives |U| ≥ |D| − pa for p
pieces, with the required timestamp separation.

If deleting z targets leaves no k-vertex directed path for some
such choices, the proxy has at most

    pa + z + (k−1)d e

misses. With O(n/L) blocks for L = ceil(H log₂(2H)), H = 1 + log* n,
bounded d and any fixed ε > 0, choose the piece size L and chunk
size ceil(cL) for sufficiently small fixed c. As in the cell
predictor, linear expected comparisons give a basis with expected
misses at most εn + z + (k−1)d e. The εn pays for pa and approximate
[grouped prediction](../general/GROUP_FUTURE.md), using the exact
solver for bounded L. The analysis uses the exact proxy, so the
paths are defined before prediction error. A sufficiently small
error fraction on every required minor suffices for
[fresh repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
We have no universal bound on e or on the path packing.

[Lean](../../LinearMatroid/BlockCompetitors.lean) checks legality,
the suffix rank test, both rank bounds, persistence of a blocked
target, the cutoff implication and the triangular rank bound.
The path packing and comparison arguments
are written proofs. The [checker](../../scripts/check_block_competitors.py)
tests all ideals and all donor subsets on seeded small binary matroids.
