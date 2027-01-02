# Optimise across arbitrary sibling shuffles without learning them

[One random batch](WINDOW_BATCH.md) gives linear comparisons and expected O(d) error for binary shuffles, with a sharp separation from fixed batches.

Give any matroid a rooted tree on its n labels. At each internal
node v the kᵥ ≥ 2 children can be permuted arbitrarily. Concatenation
recursively gives a leaf order. Define

    H(u) = 1 + log* u,     L(u) = H(u) log₂²(2H(u)),
    W = Σᵥ kᵥ L(kᵥ),       R = L(n) log₂(2L(n)).

For any true strict order let d be the fewest labels whose removal
leaves a subsequence of such a shuffle. No permutations, exceptional
labels or d are supplied.

**Theorem.** Exact minimum basis optimisation takes expected

    O(n + W + dR)

weight comparisons on each input. Prediction alone costs O(n + W)
in expectation and misses at most 17d winners on every run. Even
adversarially dependent shuffles are allowed. Structural work is free.
The tree may be obtained through preliminary comparisons at extra cost.

For example, W = O(n) on the [level replay obstruction](../lower-bounds/LEVEL_REPLAY.md).
At child size s the degree is 2^s, contributing n L(2^s)/s. This
sums to O(n), since s at least doubles and L(2^s) = O(√s).
Thus replaying general order tests can cost Ω(n log* n) while
**every matroid** admits an expected linear exact solver on the same
family of inputs. The [earlier count method](PACKET_GREEDY.md) gave
a linear average for independent uniform shuffles even at unbounded
W. Here the bound is worst-input and is useful for different trees.
In particular a star does still pay the general rate.

## A comparison bound for unequal multiplicities

First let k ≥ 2 keys govern groups of sizes s₁ ≤ … ≤ sₖ in a
matroid. Compare only the keys. Break ties within groups publicly
and compute the exact greedy counts. For H = H(k) the cost is

    O(Σ_{i<k} H log₂²(2H + sᵢ)).

**The largest group is free in this sum.** The statement also applies
to normalised monotone integer submodular increments with upper
bounds sᵢ on singleton values, using [symmetric copies](../repair/COUNT_REPAIR.md).

At k = 2 compare once. Otherwise put the floor(k/2) smallest groups
last provisionally. Recursively compute the counts in the first half
(the larger groups) with the small ones deleted. Guess zero for each
small group. If m is the largest postponed size, total absolute
forecast error is at most 2km. Indeed actual heavy counts can only
decrease when light keys are restored among them. The total decrease
is at most the actual total light count, by monotonicity of full
rank. The same reasoning works for submodular increments.

Use [forecast repair on keys](PACKET_RATE.md) on all k groups at
cost O(k H log₂²(2H + m)). Charge this to the next light half of
the recursive call on the larger groups. It contains at least k/6
groups each of size at least m. For a recursive call of size two
use its smaller group. These charged sets are disjoint across the
splits, omit one largest group, and the final two-key comparison
costs only one extra unit. All guarantees are conditional on the
actual input of each call.

## How to compute a shuffled answer

Choose one representative per child and conceptually order siblings
by their representatives. This defines a proxy shuffle Q. At a node
with current matroid N compute the counts in that child order by the
preceding algorithm, paying one comparison of actual representatives
per requested comparison of keys. The algorithm never asks for the
sibling order itself.

As in [packet greedy](PACKET_GREEDY.md#3-recover-a-child-minor-from-counts-alone),
enumerate all N-bases with the returned counts. Their projections
onto each child are exactly the bases of its interval minor in Q.
Indeed the counts saturate every actual sibling prefix. Conversely
any choices of bases in the interval minors concatenate to a basis
with those counts. Thus we can reconstruct these minors and continue
independently, obtaining greedy(Q).

For a nonlargest child of size s at degree k the charge is

    O(H(k) log₂²(2H(k) + s)) = O(L(k) + √s).

For s ≤ H(k)^4 use the first term. Otherwise use H(k) ≤ s^(1/4)
and log₂²(2+s) = O(s^(1/4)). Charge √s equally to descendant leaves.
Along a path nonlargest sizes at least double going upwards, so the
sum of these charges is O(1) per leaf. This is why an unbalanced
tree with many tiny children beside a giant one is affordable.

## Representatives robust to errors

It suffices to choose a label in every child having at least 1/16 of
its labels on each side in true order, including the chosen label.
This can be done for **all** children together in deterministic O(n)
comparisons.

Lay out leaves by any fixed traversal so every child is an interval.
Pad on the right to a power of two with public largest keys. Every
interval of size s contains an aligned dyadic block of length ≥ s/4.
For s ≥ 2 use the largest power of two at most s/2. Use a singleton
directly. We need just a central label in each aligned block.

Merge sorted summaries up this binary tree. Entries have equal
weight within a level, starting at weight one. At height 2j for
j ≥ 4 keep only the even positions (one-based) and double their
weights. This preserves total mass. At each threshold the estimated
prefix mass never exceeds the truth. Merging adds deficits and a
compaction adds at most one old weight, 2^(j−4). Relative deficit
in any block is therefore at most

    Σ_{j≥4} 2^(j−4)/2^(2j) = 1/128.

Take the first entry reaching half the weight. The true weak prefix
has size at least half the block, and the true strict prefix has size
at most (1/2+1/128) of it. Each side thus contains at least a quarter.
At height h the lists have length O(2^(h/2)), so the total merge
bill is O(n). No sorting of large child sets is required.

## The error is charged just once

Fix any d deletions witnessing the promise. Call a child bad if at
least 1/16 of its labels are deleted. Maximal bad children are disjoint
and have total size at most 16d. Ignore them and the original deletions.
For two remaining leaves, at their lowest common ancestor both child
representatives lie between the extreme undeleted members of their
respective children. This holds even for a representative that was
itself deleted. The two ranges are disjoint and ordered correctly.
Thus Q and the true order agree on all remaining labels.

Each missed winner uses a disjoint reversed pair by the
[feasible matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching),
so there are at most 17d misses. [One prediction repair](../repair/SAMPLE_POTENTIAL.md)
on the original matroid proves the stated exact bound. There is no
promise on the order in any repair child.

In fact the proxy comparison cost bound holds for arbitrary child
keys simulated by single comparisons. One can use the maximum
matching size of true exchanges reversed by that proxy in place of
17d. Thus the criterion only needs to control **competition**.
A layout that works on all required dual minors with W = O(n) and
expected reversed matching size ≤ n/96 would suffice by
[fresh repair](../repair/PREDICT.md). No universal construction is known.

[Lean](../../LinearMatroid/ShuffleCounts.lean) verifies the local count
and charging estimates, summary compaction and median inequalities,
and the effect of deletions on representative order. The overall
algorithm, cost summation and composition are written proofs.

[Finite checks](../../scripts/check_shuffle_counts.py) exercise count projections,
deletion decoding, and dyadic summaries on shuffled trees with and
without misplaced labels.
