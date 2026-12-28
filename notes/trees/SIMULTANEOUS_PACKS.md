# Preparing comparisons before we know which pairs matter

[Shared representatives](SHARED_REPS.md) give exact expected
O(n log₂(2+kK)) comparisons for fractional exchange-edge covers
of width k and total weighted tree size Kn. This removes both the
log of log-star and the need for a per-label load bound.

On the staircase we'd like to compare the private pairs. On a uniform
matroid every winner may need to precede every loser. A single procedure
can handle both if we know a suitable tree. It never guesses a basis.
In particular, when a pair of representatives is compared, **both**
labels remain available as evidence.

## A simultaneous guarantee

Put n labels at the leaves of a known tree of maximum degree three.
Fix a strict order (break ties publicly). Write x → y for a requested
inequality x < y. For each edge cut and each direction across it, look
for a list of requests

    x₁ → y₁, …, xₛ → yₛ     with no xⱼ → yᵢ for j > i.

All sources lie on one side and all targets on the other. Call the
maximum length the triangular length. A rectangle has length at most
one, whereas a matching crossing the cut has length equal to its size.
Adding true requests can *decrease* this parameter.

**Theorem.** Given k ≥ 1 and 0 < δ < 1, make deterministic
O(n log₂(2+k/δ)) comparisons. Afterwards choose **any** graph of true
requests with triangular length at most k across every directed cut of
the tree. There exists a set Z of at most δn labels such that every
request avoiding Z follows by transitivity from the comparisons.

The graph and Z can depend on the order and transcript. We never have
to find either. A transitive proof may pass through Z.

## Compare, then compress

Use the nested partitions of [delayed packs](../structure/DELAY_PACKS.md).
At stage j starting with j=1, blocks are the nonempty leaf sets of
components after cutting edges Dⱼ. The cut sets decrease by inclusion,
so blocks only grow. Maintain two independent partitions into packs,
initially singletons. An upper pack keeps its maximum as representative,
a lower pack its minimum.

1. In each block sort the union of both kinds of representatives,
   removing duplicates. Do this **before** changing either family.
2. Pair consecutive upper packs by increasing representative. Unite
   each pair and keep the larger representative. Leave an odd last
   pack alone.
3. Independently pair lower packs in decreasing order and keep the
   smaller representative of each pair.

Finally sort the union of all remaining representatives globally.
The comparisons prove x ≤ upper(x) and lower(x) ≤ x throughout.
The two copies of a label can have quite different partners.

## Why the exceptions are few

Fix the graph afterwards. Replay the algorithm, ignoring requests
incident to labels already charged to Z. Before each stage every
remaining request between different blocks satisfies in the true order

    upper(x) < lower(y).

Initially this holds even within blocks. When a request first becomes
internal, the sort proves the middle link of

    x ≤ upper(x) < lower(y) ≤ y.

We can forget that request forever. It remains to protect the external
requests during compression.

First advance only the upper representatives. For every new upper pack
with a violation, pick one live external witness x → y with
newUpper(x) ≥ oldLower(y). Do this simultaneously, then charge all
labels of those packs. This restores the invariant with lower
representatives still unchanged. Charging never changes the algorithm.

Assign each such pack to the first oriented cut edge on the path from
its block towards y. Packs assigned to the same oriented edge come
from one block and their witnesses cross that edge. Order them by
increasing new maximum. Consecutive pairing gives, for j > i,

    oldUpper(xⱼ) > newUpper(xᵢ) ≥ oldLower(yᵢ).

A request xⱼ → yᵢ would have been live and external just before this
pass, contradicting the invariant. So these witnesses form a triangle.
At most 2k|Dⱼ| upper packs are charged. Now advance the lower family
by the same argument with order reversed and graph transposed.
Reversing the witness list preserves triangular length under transpose.
The final sort handles every remaining request.

A stage-j pack has at most 2^j labels. Consequently

    |Z| ≤ 4k Σⱼ 2^j |Dⱼ|.

The proof also permits the actual directional lengths in place of k,
summing over oriented cut edges at each stage.

## Choosing the scales

Take C = ⌈32(k+1)/δ⌉ and tⱼ = C·8^j. Use stages with tⱼ < n.
Root by subdividing an edge (n ≤ 1 is trivial). At each scale
independently, work bottom up, cutting off a residual subtree once
it reaches tⱼ leaves. Each cut removes fewer than 2tⱼ leaves since
each child contributed fewer than tⱼ. Keep the root remainder.
There are at most n/tⱼ cuts. Let Dⱼ be the union of the cuts at
this and all larger scales. This only refines the blocks and gives
|Dⱼ| ≤ 8n/(7tⱼ). The loss is at most
(32kn/(7C)) Σⱼ≥₁ 4^(−j) ≤ δn.

The pack count per family satisfies N₀=n and
2Nⱼ ≤ Nⱼ₋₁ + 1 + |Dⱼ|. Multiplying by 2^(j−1) and summing gives
Nⱼ = O(n/2^j), since 2^j ≤ n and Σ 2^j/tⱼ is bounded.
Sorting costs O(Nⱼ₋₁ log₂(2tⱼ)) per stage, including the global sort
at the first omitted scale. Summing gives the claimed bound.

## Hidden quotas and a sharp lower bound

For [tree prices](TREE_PRICES.md), refine high degree nodes with
unmarked binary nodes. Request every x → y from a winner x inside
the first marked ancestor of a designated outsider y. Across a subtree
cut, an outside target seeing any inside winner sees all inside winners.
Inside targets seeing outside winners all use the same first marked
ancestor strictly above the subtree. Each direction is a rectangle.
Thus k=1 gives O(n log₂(2/δ)), improving the [earlier
budget](PRICE_BUDGET.md).

This dependence is necessary for the simultaneous task. Take
δ ≤ 1/32, m = ⌊k/(4δ)⌋ and n a multiple of m. Join disjoint
m-leaf subtrees by a binary tree. At a transcript leaf take a maximum
matching of incomparable pairs within each block, capped at k pairs.
Orient them by the true order. Every tree cut splits at most one
block, so the union qualifies. Every pair needs a distinct exception.
Thus at most δn/k ≤ n/(4m) blocks reach the cap. Elsewhere deleting
the matching endpoints leaves a forced chain of at least m−2k ≥ m/2
labels by maximality.

Draw independent uniform internal orders with fixed order between
blocks. Each transcript leaf has probability at most

    (⌊m/2⌋!)^(−3n/(4m))

because those chains are fixed by the transcript. The binary transcript
therefore costs Ω(n log₂(k/δ)) comparisons even in expectation, also
for Las Vegas algorithms by fixing the coins. For k=1 mark each block
root and choose just the selected sources as winners and their partners
as designated outsiders. This proves the same lower bound for tree
prices. It says nothing superlinear about finding one optimum.

[Rank gaps](NEAR_CIRCUITS.md) apply the theorem to matroids.
[Lean](../../LinearMatroid/SimultaneousPacks.lean) checks the local invariant
step, triangular obstruction, reversal and transitive certificate.
The scheduling, counting and lower bound are written proofs.
[Finite replay](../../scripts/check_simultaneous_packs.py) tests both passes and the
resulting transitive closure with deliberately aggressive compression.
