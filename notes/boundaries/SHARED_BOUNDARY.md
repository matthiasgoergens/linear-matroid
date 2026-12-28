# Sharing a boundary can still force sorting

[Predicting cut bits](CUT_DECODING.md) bounds the gain of every
independent batch by twice the mean count range of a random union
of colour classes of the possible-exchange graph.

[One region](../packets/VIRTUAL_SORTING.md) can require sorting its internal
keys to find all conditional decisions. That example had quadratically
many outside copies. Can we pay for each outside label once across
a partition of the ground set?

**No.** Even a single Boolean function of the regional answers
can take Ω(N log₂ N) expected comparisons on N labels in the worst
case, for always-correct algorithms. This holds for a partition
matroid. The known comparisons are disjoint chains and each region
has no internal possible exchanges. The **ordinary optimum** on
these very matroids costs O(N) comparisons by selection in each group.

The distinction is which comparisons define the question. For each
region U, condition on the given transcript P and the true order
inside U **alone**. May a particular target lose in some extension?
Equivalently, does it lose in the [early scan](../packets/VIRTUAL_RANGE.md)?
The algorithm may compare any labels, across regions too. Those
comparisons help it learn the answers but do not change P in the
definition. Different regions can require incompatible witnesses.

## One copy for an entire column

Use b rows of k keys each. Row a is a region consisting of keys
xₐⱼ and targets tₐᵢ for 1 ≤ i,j ≤ k. There are just k² additional
labels cᵢⱼ, shared by all b rows. The entire transcript consists of

* one chain x₁ⱼ < ⋯ < xᵦⱼ < c₁ⱼ < ⋯ < cₖⱼ per column j,
* one chain tₐ₁ < ⋯ < tₐₖ per row a.

Each key is a free singleton. For each i take one uniform group
containing the b targets tₐᵢ and k copies cᵢⱼ, with quota b−1+i.
Put the copies of each column in their own additional region.
Each region meets each group at most once, so no internal swap
can affect greedy. The chains take fewer than N generating
comparisons, where N = 2bk+k².

For row a the early scan has all b−1 foreign targets of group i
before tₐᵢ. Copy cᵢⱼ can precede tₐᵢ precisely when xₐⱼ does.
Indeed schedule foreign targets and earlier rows' keys first.
Immediately after each local key put the rest of its column chain.
This realises all these possibilities together for row a. Hence

    tₐᵢ can lose given row a  iff  at least i row keys precede tₐᵢ.

This cancellation of the b−1 foreign targets lets one set of k²
copies implement b separate instances of the same test.

## A single bit

Ask whether the displayed condition holds for every a,i. Hard inputs
put rows in separate intervals, in row order, then all copies in a
fixed legal order. In each row alternate one key and one target,
with the keys in an arbitrary permutation. All answers are yes.
Moving a target just before its adjacent key changes the global
answer to no, preserving the transcript. Consequently the algorithm
must compare each such adjacent pair on that hard input.

Two hard inputs reaching the same leaf must put each key no later
in the second row permutation than in the corresponding first one,
since the adjacent comparisons on the first path hold on the second.
Thus all permutations coincide. There are (k!)^b distinct leaves,
so the uniform hard distribution costs at least b log₂(k!) comparisons
on average by the binary prefix code bound. Fixing the coins of a
zero-error algorithm and averaging proves the randomised claim.
Take b = k to get N = 3k² and the stated sorting bound. Sorting
each row also suffices.

In fact the ordinary optimum is identical on the hard inputs and
the adjacent perturbations. All targets come before all copies and
fit their quotas. The remaining places go to a fixed set of copies.

## Even an adaptive choice of direction at every position

Add a second target uₐᵢ at every position and k² lower copies dᵢⱼ.
Prepend d₁ⱼ < ⋯ < dₖⱼ to each column chain. Replace each row's
target chain by tₐ₁ < uₐ₁ < ⋯ < tₐₖ < uₐₖ. Keep the original
groups and add one group for each i consisting of uₐᵢ for all a and
dᵢⱼ for all j, with quota i+1. Keep u in its row and d in its
column. The original early test is unchanged. The late test is

    uₐᵢ can win given row a  iff  at most i row keys precede uₐᵢ.

Every earlier key forces its own lower copy before the target.
Conversely put earlier column members just before each local key,
all later column members at the end and all foreign targets last.
This attains the minimum predecessor count in each new group.

On hard inputs put lower copies first, then disjoint row intervals
with triples key, t, u, then upper copies. Allow the algorithm to
choose **either** of the two displayed tests at each (a,i) and
report its truth value. Both are true here. Its choice may depend
on every comparison it has made. It must be right on all inputs.

At a hard leaf, within each row close the target chain and its
internal comparisons transitively. All within-row extensions can
be substituted independently inside the fixed row intervals.
For an early test, at least i keys must be forced before tₐᵢ.
Otherwise place the target immediately after its predecessors,
contradicting its reported yes. For a late test at least k−i keys
must be forced after uₐᵢ, by placing it just before its successors.
Both arguments identify the **exact same prefix set** of i keys
on any hard input at that leaf, since exactly i are earlier there.
The leaf therefore still determines every permutation. Now N = 5k²
when b = k. This also rules out choosing one common direction
for the entire row and returning all its corresponding endpoints.

Even choosing only a fixed positive fraction of the bk positions
costs Ω(bk log k) for growing k. If s positions are answered in a
row, at most (k−s+1)! permutations remain, by the
[prefix counting argument](../packets/VIRTUAL_SORTING.md#even-partial-or-approximate-target-answers).
A fixed positive fraction of rows must each have a fixed positive
fraction of positions answered. The choices are fixed at a leaf.

## Consequence for the search

In the first construction, taking **all rows together** as a single
region moves the early release of a copy to the *last* of its key
predecessors. Only the final row supplies those anchors. On the
hard inputs this removes the b independent permutations from the
query. Likewise a real comparison separating all targets from all
copies at once settles their ordinary status. Such separation can
be checked with linear comparisons by comparing the largest target
with the smallest copy. Charging for a boundary once must exploit a
common ordering or allow new comparisons to change the questions.
Merely sharing storage, quotas and comparison results does not work.

## Formal scope

[SharedBoundary.lean](../../LinearMatroid/SharedBoundary.lean) proves the
quota cancellation and threshold calculation, path separation,
(fact k)^b ≤ 2^depth and a logarithmic depth bound for the one-bit
product. Queries are comparisons within any chosen row, arbitrarily
interleaved. On the restricted inputs every other comparison is
constant, so can be removed. The full matroid construction, reduction
to those queries, expected bound and adaptive two-direction variant
are written proofs.

[Small-instance check](../../scripts/check_shared_boundary.py) computes extremal
predecessor counts by transitive closure for every local order up to
three keys and four rows. For five keys it also checks all 7,140
pairs of distinct hard row orders for a position where neither
direction is certified by their common comparisons.
