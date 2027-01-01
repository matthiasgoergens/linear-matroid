# Pairing across partitions without requiring a direct exchange

[Pairing after sorting disjoint lists](RIVAL_ENVELOPE.md) transfers unrestricted transport bounds to perfect matchings avoiding known comparisons, including O(√k) loss on k arbitrary chains.

[Two orders](TWO_FLAGS.md) need at most one fixed comparison per rank under a front promise. Without exchange or comparison constraints, pairing costs factor one on two chains and [constant loss](CONE_PRICES.md) on any fixed number of chains.

Take two possible minimum bases B,C after the known comparisons P.
Let X = B − C, Y = C − B, d = |X| = |Y| > 0. Pair X perfectly with
Y using only P-incomparable pairs. We drop the requirement that
swapping the two labels works at B or C.

For **k partitions into P-ideals**, there is one distribution on
such matchings with

    E pairs split by A ≤ 4k s(A),   s(A) = 2r(A) − |A ∩ B| − |A ∩ C|

simultaneously for every part A. For two partitions this is a
constant where [direct exchanges](FOREST_RIVALS.md) can cost
Ω(√d). The binary example forcing that loss actually has an
elementary exact algorithm using the omitted pairs.

## More generally

Give each label a signature of membership bits in any family of
masks. Assume comparable labels have identical signatures. This
holds for partitions into ideals because the part containing the
later label must contain the earlier one. It also holds for
arbitrary masks before any comparisons.

* The factor is at most **2Δ**, where Δ is the maximum Hamming
  distance on allowed pairs. In particular membership in at most
  k masks suffices for 4k.
* For k laminar families we also get O(k log(2d)), with no depth
  factor. Here the signature hypothesis is essential to the proof.
  It is automatic for empty P but **does not follow** merely from
  being ideals in the laminar case.
* For empty P the constants from this proof halve.

Unknown pairs need not distinguish the two particular orders
witnessing B,C. When P includes every agreement of those orders,
each unknown comparison reverses. We do not impose which endpoint
leads in which order.

## A whole hierarchy for one matching

Contract common winners and delete common losers as in
[chain rivals](CHAIN_RIVALS.md). This preserves the two residual
answers and can only lower each slack. Work on X and Y, now
complementary. The graph of allowed pairs is complete between
distinct final signatures. Within a signature the edges may be
restricted. An [inversion matching](../exchanges/INVERSION_MATCH.md)
ensures a perfect matching exists.

Choose any ordering of the masks. At each prefix of this list,
partition labels into cells by the bits read so far. Let m be the
sum of maximum matching sizes within those cells. Then

    d − m ≤ Σ s(A) over the masks read.                         (1)

Indeed use [additive refinement](../cuts/ZERO_FIRST.md) on the
two witnessing orders with these masks. Both use the same direct
sum of cell minors, with their respective internal orders. Total
missed winners over the two scans are bounded by that sum. Match
their new disagreements inside cells by inversions, discarding pairs
with an endpoint on the wrong original shore. This leaves at least
d minus total misses by [the discard argument](../cuts/MASK_TRANSPORT.md#when-the-pairs-must-reverse-order).
The retained pairs are allowed because the two internal orders
respect P.

**Merge lemma.** One perfect matching has at most 2(d−m) edges
between cells at every prefix simultaneously.

Start with maximum matchings inside the finest cells and merge
bottom up. At a binary merge all opposite-shore edges between the
children are allowed. First match as many free endpoints across
children as possible in both directions. If one shore runs out
we have a maximum matching. Otherwise all free endpoints are in
one child. Break an internal edge of the opposite child and use
its two endpoints to match two free endpoints. Repeat until a
shore runs out or there is no such edge.

In the latter case every edge touches the child with free endpoints.
Its internal matching is still maximum. The sum of that maximum
and the number of vertices in the other child is an upper bound
on any matching, now attained. This proves optimality at each merge.
At a prefix with m internal edges we need exactly d−m later
gains. Each gain destroys at most one existing edge. So at least
m−(d−m) of those original edges survive. When all pairs are
allowed, maximum child matchings never leave both colours free in
one child. There are no breaks.

## Charge the masks

Fix arbitrary nonnegative integer weights. Order masks by decreasing
weight. At every positive integer threshold j use the prefix of
masks of weight at least j. The total number of splits on that
prefix is at most Δ times the number of edges between cells. Hence

    Σ_A weight(A) splits(A) ≤ 2Δ Σ_A weight(A) s(A)

by (1) and summation over thresholds. Rational scaling, continuity
and finite minimax yield the distribution statement. The ordering
and matching used for one weighted objective may depend on all
its weights.

## Long paths in k trees

First enforce all zero-slack masks by placing them first. The
merge lemma and (1) give zero crossings there, even after arbitrary
further refinements. If some positive-slack masks have positive
weight, normalise their total weight to one, dropping the other
positive-slack masks. Write S for their weighted mean slack, so
S ≥ 1. If none have positive weight the claim already follows.

In each laminar family lay weights out consecutively down each
root-to-leaf path as in [forest rounding](FOREST_RIVALS.md#rounding-paths).
Choose a uniform shift on [0,1) per family. Use this **same**
shift at every scale. At resolution j select every mask whose
half-open path interval meets the shifted grid of spacing 2^(−j).
The grids are nested. Order masks by first selection, resolving
ties arbitrarily. The expected sum of selected slacks is at most
2^j S, by counting grid points even when a mask contains several.

Let cⱼ count matching edges separated by the selected masks through
resolution j. One application of the merge lemma to the whole
hierarchy gives E cⱼ ≤ 2·2^j S. If two labels remain together,
in each family the masks containing only one endpoint form at
most two path segments that avoid the grid. Their weighted
separation is thus at most 2k·2^(−j) in total.

At depth m = ⌈log₂ d⌉ the total weighted split cost is at most

    2k [d·2^(−m) + Σ_{j=1}^m cⱼ·2^(−j)].

Indeed for a pair first separated at j ≥ 1 the corresponding
geometric tail including the terminal term pays the bound from
j−1. A pair separated already at zero costs at most one. The
expectation is at most 2k(1+2m) S. Minimax finishes as before.

## How useful are the forbidden diagonal comparisons?

On the [binary grid](FOREST_RIVALS.md#first-the-obstruction) the
columns are xᵢ = eᵢ and yᵢ = eᵢ + u for the all-ones u, with
even d ≥ 2. Each diagonal pair has identical mask signatures.
It cannot exchange at either displayed basis, yet after contracting
both labels of another index the pair becomes parallel for d ≥ 4.
This is the distinction between a fundamental exchange at a given
basis and a [possible exchange](../exchanges/SWAP_COMPONENTS.md).

Here is an exact algorithm on this presentation, for arbitrary
strict prices. Compare each diagonal pair. Call the cheaper labels
firsts and the others seconds. Let p be the dearest first and q
the cheapest second.

* If q precedes p, return all firsts except p and include q.
* Otherwise return the firsts if they contain an even number of
  y labels. For odd parity replace p by q.

This takes at most 3d−1 comparisons and linear total work given
the pairs and types. Any proper partial transversal is independent,
since a missing coordinate detects the coefficient of u in a
dependence. A full transversal is dependent exactly for odd parity,
since then and only then its sum vanishes. Once a pair is doubled
the span contains u and all unit vectors of represented indices.
Its rank is therefore one plus the number of represented indices
until full rank. If q arrives before p, greedy accepts q and the
firsts at all but the last index, ignoring further seconds. Otherwise
the sole possible rejection among firsts is p, and q fills the
vacancy if it occurs.

## Scope and checks

[Lean](../../LinearMatroid/SignatureJoin.lean) verifies the merge
plan on unmatched counts, its optimality against the four cardinality
bounds, the survival inequality and the two summations. The graph
construction, application of refinement, rounding, minimax and
binary algorithm are written proofs. [The checker](../../scripts/check_signature_join.py)
compares every merge against a separate maximum matching procedure
on 2,000 random hierarchies. It compares the binary algorithm to
greedy on all 40,320 rank-four orders and 1,000 further orders.

The remaining problem for two chains is to remove both the
logarithm and the assumption excluding comparisons across cells.
The theorem by itself does not show that asking the pairs reveals
enough membership information for general linear optimisation.
