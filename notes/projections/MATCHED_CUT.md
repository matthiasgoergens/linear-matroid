# When can a paired design remove all outsider ambiguity?

[Stable partners](STABLE_PARTNERS.md) learns one pairing for all interleavings when mean complementary overlap is small.

**[Discovering independent selections](PREFIX_BLOCKS.md).** On two
bases, expected linear comparisons suffice if contracting each prefix
of one leaves a sum of uniforms on a fixed unknown partition of
the other. Arbitrary proposed partitions give a computable error bound.

On the [staircase](../sampling/HYBRID_STAIR.md), sampling one member of every pair
fixes the number sampled at every level prefix. Independent half-sampling
has the same marginal probabilities but lets those counts wander. This
is the sense in which blocking controls a nuisance variable. The quantity
we care about here is the number of certified decisions.

Fix a partition into two bases S and T of size m. We minimise. Form a
bipartite graph with edge sx if replacing s in **S** by x gives a basis.
Only this direction of exchange is required.

**Theorem.** The following are equivalent.

1. There is an order of S such that, for every interleaving and order of
   T, the [two filters](../sampling/SAMPLE_CUT.md) on sample S decide every outsider.
2. S and T admit orders in which corresponding prefixes span the same flat.
3. The graph has a unique perfect matching.

The order in (1) prescribes the relative weights of S. We cannot impose
it on unknown weights. The theorem concerns these particular filters.

## One gap at a time

Fix a prefix P of S of size i. Imagine putting an outsider x in the gap
immediately after P. Its test results depend only on P.

* It is rejected if spanned by P.
* It is accepted if independent over P together with T minus x.
* Otherwise it is ambiguous.

Write J for the outsiders spanned by P and g for the number ambiguous.
Then

    |J| ≤ i ≤ |J| + g.

Indeed J is independent. Greedily adding T after contracting P picks
m−i labels, skips J and must take every forced acceptance. Equivalently
at least i−|J| of the skipped labels are ambiguous. This counting argument
is [checked in Lean](../../LinearMatroid/MatchedCut.lean).

Thus zero ambiguity requires |J| = i. Conversely, equality means J spans
P, so T minus x spans P for every x outside J. Independence of T then
forces acceptance of each such x. In particular a deficient gap can
actually realise all g ambiguous tests at once by placing T there.

Applying equality at every prefix proves (1) iff (2), since the sets J
are nested and grow by exactly one each time. The newly spanned outsider
is the partner of the newly added sample label. A comparison between the
two settles that outsider in any interleaving consistent with the order.

## Recovering the pairs without weights

The neighbours of x are exactly the support in S of its fundamental
circuit. Thus P spans x iff it contains every neighbour. Under (2) the
i-th outsider is adjacent to the i-th sample label and has no neighbour
later than i. This triangular graph has just the diagonal perfect matching.

Conversely fix the unique matching and draw an arrow j → i between
distinct matched pairs when sample j is adjacent to outsider i. A directed
cycle would give an alternative matching by rotating partners. A
topological ordering therefore gives the triangular adjacency above.
The first i outsiders are spanned by the first i sample labels and have
equal rank, proving (2). This also describes every permissible sample
order. All graph construction and matching work uses zero weight
comparisons.

The matching even survives random reorientation. Both members of pair i
lie in the i-th common flat and outside the preceding one, so any choice
of one per pair spans the same successive flats. If the pairs are
separated in weight by level, every orientation works. With arbitrary
weights a random reorientation may violate the order. For a proposed
orientation, checking each arrow directly could be costly. A sufficient
linear test checks the chosen topological order and compares partners,
as in [the paired threshold argument](../sampling/HYBRID_STAIR.md).

For the uniform matroid of rank m on 2m labels with m > 1, the graph is
complete bipartite. At any interior gap P spans no outsider and T minus
x together with P spans x for every outsider. Putting all outsiders there
leaves every one undecided. Balanced counts alone cannot fix that case.

The equivalences and matching construction are written proofs. The Lean
results cover the gap count and the [individual paired test](../../LinearMatroid/PairFilter.lean).
