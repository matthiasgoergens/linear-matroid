# One batch for noisy binary shuffles

[Shared window seeds](WINDOW_SEEDS.md) give the sharp interpolation for any number of possible batches.

Take a known binary tree with n distinct labels as leaves, in any
shape. At each fork the two children can be concatenated in either
order. Let d be the fewest labels to delete from an input order to
obtain a subsequence of such a shuffle. Neither the swaps nor the
deletions are given. Fix **any matroid** on the leaves.

We can predict the optimum basis with these guarantees. Error counts
missed winners. All comparisons are chosen before seeing any results.

| Batch | Comparisons | Error |
| --- | --- | --- |
| Random, no d supplied | less than 3n | at most 65d in expectation on each input |
| Fixed, supplied bound D ≥ d | O(n log₂(D+2)) | at most 49d |

Both bounds are sharp up to constants for error at most 65D on
orders with d ≤ D, for 0 ≤ D ≤ n/1024 in the worst case. The lower
bounds allow randomised decoding. The upper bounds even recover
a permutation agreeing with the input after that many deletions,
in expectation for the random batch. They need not identify the
deletions. For exact optimisation with later adaptive rounds the
[earlier representative algorithm](SHUFFLE_COUNTS.md) also works
on arbitrary branching and gives a better error constant.

## Windows and votes

Fix a public left-to-right traversal. At a fork with smaller child
size s take the last s leaves of the left child and the first s
of the right. Pair them bijectively in any fixed manner. This
window of length 2s straddles the gap between the children.
Vote for the relative order of the children using some of the
s comparisons. Use the majority, breaking ties publicly. Build the
shuffle given by all votes and run greedy in that order.

Fix a witnessing set of d deletions. A comparison missing that set
votes correctly. Write w for the number of deletions in the window.
A wrong vote can be repaired for the analysis by erasing the entire
smaller child. Indeed any two surviving leaves are ordered correctly
at their lowest common ancestor. By the [disjoint inversion matching](../exchanges/EXCHANGE_COVER.md),
each missed winner costs a distinct erasure.

Call a window dense when 8w ≥ s. The union of **all** dense windows
contains at most 48d leaves. Repeatedly take a longest remaining
dense window and discard all those meeting it. Each chosen window
of length 2s accounts for at most 6s leaves in the union and
contains at least s/8 deletions. The chosen windows are disjoint.
We can ignore this union and the original deletions at cost 49d.

## Fixed batch

Take J = ⌈log₂(2D+1)⌉ and ask min(s,2^J) different pairs in each
window. If all pairs are asked a wrong vote requires a dense window.
Otherwise more than 2D pairs were asked and a wrong vote is impossible.

The cost of a subtree with m leaves plus min(m,2^J) is at most

    m (1 + min(⌊log₂ m⌋, J)).

Induct on the children. If s < 2^J, the smaller child's capped log
increases by at least one upon passing to the parent. This pays s,
and the two child minima sum to at least the parent minimum. Otherwise
both minima are 2^J and one is available for all probes at this fork.

## Random batch

Write j = ⌊log₂ s⌋. Sample 2j+1 pairs independently with replacement.
The total over the tree is at most 3n − 3 − 2⌊log₂ n⌋. For the
induction use that the parent's floor log is at most one more than
the larger child's. Repeated tests can be shared.

At a sparse window the chance of a wrong majority is at most

    2^(2j+1) (w/s)^(j+1) ≤ 2 (w/s) 2^(−j).

This is a union bound over subsets of j+1 contaminated draws, using
w/s < 1/8. Multiply by s for the cost of erasing the smaller child.
At fixed j the gaps of these forks are separated by at least 2^j
leaves. For nested forks an entire child of the inner fork lies
between the gaps, and for disjoint forks this is also immediate.
Thus at most four such windows contain any one label, since each
extends less than 2·2^j in either direction. The sum of w at that
scale is at most 4d. Summing the geometric series adds at most 16d.

## A sharp obstruction for a fixed batch

Use the [dyadic binary matroid](../exchanges/DYADIC_PRICES.md) with
N a power of two, n = 2N+1. Put z at one child of the root and
a complete tree on the N pairs at the other, splitting each pair
into two leaves. Start with the natural order p. At each scale s
we may swap the halves of **any subset** of the N/(2s) blocks of
2s pairs. Each swapped block independently costs s missed winners
from p. This follows from the same triangular calculation because
each earlier block spans exactly its own coordinates modulo z
and the earlier prefix. Crossing comparison sets are disjoint
between blocks and between scales.

Suppose D ≥ 1. For each power of two s ≤ D we claim a fixed graph
needs at least N/300 tests crossing that scale. Otherwise take the
L = ⌈140D/s⌉ blocks with fewest such tests. There are enough blocks
since Ls ≤ 141D ≤ N/2. Their total number of crossing tests is at
most the proportional share

    (N/300) L·2s/N ≤ 282D/300 < D.

Compare p with the shuffle swapping just these L blocks. Their
bases differ by Ls ≥ 140D misses. Move one endpoint of every
queried crossing in these blocks to the very front in **both**
orders, in the same fixed order, moving each chosen label only
once. At most D labels moved. Every queried comparison now agrees,
and deleting those labels witnesses the promise. The two new bases
are still at distance at least 138D by the disjoint inversion bound.
The same distribution of rank-sized predictions cannot have
expected distance ≤ 65D to both. Summing over scales proves the
fixed lower bound.

Even with random batches use independent fair swaps of the N/2
bottom blocks (s = 1), with no deletions. An untested block has
two disjoint possible local answers of size two and its bit stays
fair. Each such block costs at least one expected miss, by counting
half the symmetric difference on its four labels. Hence at least
N/2 − 65D comparisons are needed in expectation. This also covers
the fixed case D = 0.

## What this says about fractional priorities

For the exact shuffle promise one representative comparison per
fork with weight √s on both lists suffices for the [product criterion](../exchanges/POSTERIOR_ROWS.md).
Different orientations cost at most s erasures each. The sum of
weights is O(n) because each leaf charged 1/√s within a smaller
child sees those sizes at least double upwards.

For noisy inputs fix a realised random batch. Give each sampled
pair weight √s on both lists, adding weights on repetitions.
The sum is still O(n) by the same argument with
(2⌊log₂ s⌋+1)/√s per charged leaf. For two inputs the two decoded
shuffles disagree at a fork only if at least one vote changed.
Thus products pay for their basis distance. To cover the original
answers add the two individual decoding errors as slack. For any
prior a single batch exists with mean individual slack at most
65 E d. Two independent posterior draws pay that slack twice on
average by the tower property. Here the direct decoder already
gives the stronger single charge. The general question is whether
prior-dependent lists with small **mean** slack can be constructed
without a supplied tree.

## Formal scope

[WindowBatch.lean](../../LinearMatroid/WindowBatch.lean) proves the
two cost bounds by structural induction, the sparse probability
arithmetic, overlap and dense interval inequalities and the final
indistinguishability arithmetic. The sampling argument, packing of
intervals, decoding and matroid reduction are written proofs.
