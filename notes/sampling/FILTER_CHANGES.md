# Learn all one-bit changes to a random minor's filter

Choose any matroid on n labels, a fixed strict cheap-first order
and any prediction mask R. Take independent sample bits of rate p,
0 < p ≤ 1, giving S. Unsampled labels in R are contracted, other
unsampled labels deleted. Call the free greedy basis F(S).

Define Kᵢ(S) by putting i into the sample and asking if i wins.
This is the full filter, with a bit even for absent labels.
For each j let S^j toggle just j. How many comparisons do we need
to learn all n² bits Kᵢ(S^j) given only F(S)?

**Theorem.** For every fixed matroid, mask and order we can learn
K(S) and the entire table in expected O(n/p) additional comparisons.
In particular a constant-rate sample costs only linear overhead.
R can be dependent or empty. The algorithm uses no order information
about F(S) from the original solve. Unweighted computation is free.

More precisely let D be the number of ordered changes

    (i,j) with Kᵢ(S^j) ≠ Kᵢ(S).

For every realised S the expected extra cost is O(n+D). Under
independent sampling each column has expected weight at most 1/p.
For an absent pair i,j this reports the membership of **both** in
the solve with both added. It also handles deletions and mixed
contraction and deletion contexts. It does not report all changes
on third labels under two insertions.

For example after a single ordinary restriction solve one can tell
exactly which insertions would make each provisional winner lose,
and which single deletions would bring each rejected label back.
The [two-outsider union](../projections/CLASS_SELECTION.md) already finds
victims without naming the triggering insertions. Here we get the
whole incidence relation at constant sample rate.

## Why so few bits change

Ignore i's own coin in both tests. Its decision tests rank over
the forced labels other than i and the cheaper sampled labels.
Toggling j can only add or remove j from this predecessor set.
If i changes then j spans i modulo the common predecessors and
conversely. Once a **sampled** i has changed, every later sampled
label has all those common predecessors and i itself. Hence j is
already spanned there. At most one sampled label changes per column.
This includes removals and does not require a basis as reference.

For i ≠ j the event of a change in cell (i,j) ignores the coin of
i. The diagonal never changes. Thus for each j

    p E[number of changes] = E[number of sampled changes] ≤ 1.

The same identity with individual weights pᵢ holds for independent
unequal rates. This explains why a sampled victim calculation can
control the whole table, but still leaves the problem of finding
the changed cells.

## Initial comparisons

Compute F(S^j) for every j from F(S). For an absent outsider this
is ordinary insertion. For a present outsider use deletion, or
insertion in the dual. For a row in R use exactly these operations
in the reversed dual with reference E − R. Indeed the free minor
there is the dual of the primal free minor on the same sample.
Each insertion either increases rank or evicts the most expensive
element of a fundamental circuit, allowing the new element itself.
All these requests take expected O(n) comparisons by
[batched set maxima](../../THEORY.md#verification-and-sampling).
This gives K(S), the unchanged diagonal and all entries with i in S.

It suffices to find losses of Kᵢ for absent i. Repeat in the
reversed dual to find gains. A loss requires j to move earlier.
The possible movers are

* absent outsiders entering the scan at their true price,
* sampled rows moving to the contracted set.

Write C = R − S. The two types of absent **tested** labels need
different algorithms.

## Tested label in C

Only test i with Kᵢ(S) = 1. In the reversed dual, i is a deleted
outsider. For each earlier mover j consider adding i to S^j in
that dual. The optimum before adding i is known by complementation.
The new i wins automatically if it increases rank. Otherwise it
wins exactly if some exchangeable member of that optimum is more
expensive in the dual. All candidate sets are known structurally.

Use [spanning active cells](../batches/CELL_SPAN.md) on the possible
comparisons. Each true cell covers all pairs (i,j) for which it
witnesses such a win. The number of covered pairs is a monotone
integer submodular function of the cells and at most D on the true
cells. Automatic wins are handled separately. A spanning subset
reveals exactly the covered pairs in expected O(n log₂(2+D/n))
comparisons. Dual wins here are precisely the requested losses.

## Tested label outside C

Let U be the absent outsiders with Kᵢ(S) = 1 and J the sampled rows.
An absent outsider outside U cannot cause a loss. Its cheaper
sampled predecessors already span it before it can affect anyone.

In M/C use A = F(S) as an old independent set, extending it to a
basis with artificial copies of labels priced after all real labels.
Give each member of U and J its own incoming copy, parallel to the
original, even if the original belongs to A. Equivalently take the
parallel extension before restricting to the old basis and incoming
copies. For each i in U the old basis labels cheaper than i span
exactly what the cheaper sample spans. Build the
[parallel tree](../projections/PARALLEL_TREE.md#the-tree-of-dates)
on U and J with a loop root. Its construction costs expected O(n)
comparisons and works even if the resulting classes are dependent.

For each i in U explore its component using initial edges and edges
dated strictly before i. The root is absent from this component.
Every other reached label j is parallel to i after contracting the
old cheaper prefix.

* If j belongs to J it cannot already be cheaper than i, as it
  would then be a loop. Moving it to the front kills i.
* If j belongs to U and is cheaper, inserting j kills i.
* If j belongs to U and is dearer, inserting **i kills j**.
  Indeed i spans j over the prefix at i and this persists at j,
  where j was still a nonloop before insertion.

Conversely every relevant loss of i is found. Its mover was absent
from the effective prefix, and adding it makes i a loop, so it
must have been in i's parallel class. A pair of U vertices can be
visited twice. Every nontrivial visit pays for a changed cell of
one orientation or the other, with multiplicity at most two.

To avoid scanning a high-degree vertex on every visit, heapify its
incident edges by date in a binary min-heap. All heaps together
cost O(n) comparisons to build since every tree edge occurs twice.
To list the edges before i, descend only through successful nodes.
There are at most two child tests per success and one root test
per visited vertex. Every successful edge lies within the reached
tree component. Thus all searches together cost O(n+D), including
the price comparisons to orient reached pairs. No order of all
the edge dates is required.

## A sharper sampling bonus

For ordinary restriction (R empty) put z = E|K(S)|, let qᵢ be the
individual keep probabilities and L = Σ qᵢ(1−qᵢ). Let W be the
expected number of distinct kept labels, sampled or absent, that
can be killed by one insertion. They all lose globally. Write
A for the expected number of such ordered killing pairs with
**sampled** victim. Then

    W A ≥ L²,       A = (1−p)(z − d E[r(S)]/dp).

For the first inequality use the [one-sided resampling bound](GROUP_VICTIMS.md#a-one-sided-inequality-for-arbitrary-product-spaces)
on each keep bit. The conditional sum of downward redraw
probabilities is p times the number of killing insertions.
Its expected sum over labels is A by the own-coin identity.
Cauchy–Schwarz gives the result. For the equality, each absent
kept entrant kills one sampled winner unless it increases rank.
The former candidate count has expectation (1−p)z. The expected
number of absent rank increases is (1−p) times the derivative,
by differentiating the finite product measure one coordinate
at a time.

Thus the expected rejection count is at least n−z+L²/A when A>0.
This is an accounting improvement over counting sampled victims
alone. For disjoint parallel pairs it certifies every loser even
when neither member of a pair was sampled. A circuit may require
many simultaneous insertions, so the bound does not guarantee
enough decisions to pay for the original solve on arbitrary inputs.

## Checks

[Lean](../../LinearMatroid/FilterChanges.lean) proves the expected
per-column inequality from the rank axioms and strict order, and
the reverse charge and earlier-label exclusion for the tree visits.
The data structure, duality reduction and sampling bonus are written
arguments. The [finite check](../../scripts/check_filter_changes.py)
compares the two-polarity decomposition with direct rank tests on
91,136 masks. It substitutes direct parallel-class tests for the
tree and tests every binary two-row presentation on four labels
with every reference mask, plus 100 eight-label instances.
