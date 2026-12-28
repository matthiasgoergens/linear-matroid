# Linear comparisons when siblings can interleave

The [shuffle algorithm](SHUFFLE_COUNTS.md) allowed an arbitrary
permutation of the children at each node, keeping each child together.
Here a child may leave and return many times. The algorithm never
learns the runs. Its approximate groups at one level are the input
to the next, so it is important that errors do not multiply.

**Theorem (written proof).** Give any matroid on n labels a public
hierarchy as follows. Leaves have height zero. At height h+1 each
node has the same number of children, at least two, all of height h.
Let s_h be the number of original leaves under a height-h node.
Assume 1 + log* s_h is bounded by a fixed polynomial in 1+h.

Read the actual cheap-first order restricted to each parent, writing
the child names. For a height-h child v let g(v) be its number of
runs minus one in this word. Assume for fixed C ≥ 1 and 0 ≤ α < 1

    Σ_{v at height h} g(v) ≤ C (n/s_h) 2^(αh)                 (1)

at every nonroot height. Then exact minimum basis optimisation takes
**O(n) expected weight comparisons on every such input**, with free
structural computation. The constants can depend on C, α and the
polynomial. Use public tie breaks. The algorithm can be made always
correct even when (1) fails.

For example this includes the [level replay tree](../lower-bounds/LEVEL_REPLAY.md)
with 2^s children of size s, now with up to 2^(h/2) interruptions
per child on average. The restriction to the parent matters. Labels
from other parents can intervene arbitrarily at this level, subject
to the higher-level conditions. No independence of the interleavings
is needed. Even on a binary tree, writing ABAB for two pairs in each
four-leaf node and concatenating higher up needs at least n/4 deletions
to become a contiguous shuffle on that same tree.

## Work on a restriction of the original layout

Repair will ask for predictions on arbitrary m-label subsets, 0 < m ≤ n,
with arbitrary matroids and possibly reversed order. Keep the original
tree and the original sizes. Erasing letters or reversing the word
cannot increase any child's number of interruptions. Set

    α < β < 1,       δ = ε m/n,
    cap(h) = max(1, floor(δ s_h / 2^(βh))).

Take ε ≤ (1−2^(α−β))/(96 C). One can use rational α,β by increasing
α slightly if necessary, and a sufficiently small dyadic ε. The
caps never decrease since s_{h+1} ≥ 2s_h. The root needs no cap.

Each leaf present starts as a singleton packet. Every packet has
a real label as representative and a recursively specified internal
order. At an internal node pool the packets from all its children.
The conceptual order concatenates them by increasing representative.
Partition that order into consecutive packets of size at most the
new cap, **never splitting an input packet**. Use the representative
of the first constituent as the new representative. At the root
just concatenate. Ignore empty nodes.

We need the groups and representatives, not the order of constituents
inside each group. With k input packets of total size w and cap a,
stop if w ≤ a. Otherwise select a weighted median of the representatives
with packet sizes as weights, make that packet a group of its own
and recurse on the strict sides. Both side weights are at most w/2.
Weighted selection takes O(k) comparisons by pivoting on ordinary
medians and recursing on at most half the representatives. A minimum
scan supplies the representative of any unsplit group. The total is

    O(k (1 + log₂(1+w/a)))

comparisons. There are at most 1+4w/a output packets. Indeed at depth
j there are at most 2^j splits and splitting requires 2^j < w/a.
Each split adds at most two groups.

This constructs another tree whose internal nodes are the packets
with their constituent packets as children. Suppress unary nodes.
Each sibling order is specified by actual representative comparisons.
Compute the exact greedy basis of this **proxy order** by the
[count algorithm](SHUFFLE_COUNTS.md#how-to-compute-a-shuffled-answer).
At each node the counts determine the child minors without learning
the full sibling permutation. Representatives from different siblings
are distinct. The same label can represent packets at several heights.

## Why errors only add

For the proof maintain live labels. At each node the live subsequence
is in true order. Each packet has a live representative, and its
live labels are at least that representative and strictly below
every later representative at the node. Initially this holds trivially.

When combining children, discard from the proof any live label x
for which a sibling label occurs strictly between its representative
and x in the true parent order. Include even previously discarded
sibling labels in this test. Representatives themselves stay live.

In a child, charge a newly discarded label to the first interruption
after its representative and before that label. A single interruption
can only receive charges from one packet. Otherwise the later packet's
representative is before that interruption, yet the earlier packet
has a live label beyond it, contradicting the invariant. Thus the
loss at child v is at most g(v)(cap(h)−1).

The remaining live labels in each old packet precede every later
representative from the same child by induction and every later
representative from a sibling by the discard rule. Sorting packets
by representative therefore preserves the true live order. Coalescing
consecutive packets preserves the invariant with the first representative.
There is no need to detect a single discard in the algorithm.

By (1) the loss at height h is at most

    C (n/s_h) 2^(αh) δ s_h / 2^(βh) = C ε m 2^((α−β)h).

The sum is at most m/96. Two orders agreeing off d labels have
greedy bases at distance at most d in missed winners. Indeed delete
those labels in both orders. Both surviving winner sets are contained
in the same restricted optimum of rank at most the original rank,
and at most d labels were deleted in total as distinct identities.
More explicitly, if the two full bases contain a and b deleted
labels, their intersection contains at least r−a−b surviving labels
and at least a+b−d deleted labels. This proves the prediction bound.

## Pay for sparse calls

Write z = 1+log₂(n/m). The total number K_h of packets passed upward
from height h is at most m. It is also at most

    n/s_h + 4m/cap(h) ≤ O_ε(n 2^(−(1−β)h)),

using cap(h) ≥ δ s_h / (2·2^(βh)) and s_h ≥ 2^h.
Grouping these packets at their parents costs O_ε(K_h (1+h+z)),
since even s_{h+1}/cap(h+1) ≤ 2·2^(β(h+1))/δ.
Root concatenation needs no grouping work.

In the new tree, all the nodes formed at this merge have total
child count at most K_h and maximum degree at most s_{h+1}.
The shuffle count bound therefore costs at most K_h times a fixed
polynomial in 1+h, plus O(m) overall. This step uses the polynomial
hypothesis on log* s_h. Sorting the sibling representatives could be
much more expensive.

Sum using K_h ≤ m up to height ceil(z/(1−β)) and the geometric
tail above it. Total expected prediction cost is O(m z^D) for some
fixed D. In particular it is linear on the original instance.

### A general repair observation

The same reasoning below works for any predictor with this sparse
cost on every restriction needed by [fresh repair](../repair/PREDICT.md).
That recursion has at most three children and expected total child
size at most 31m/32 conditional on the current input. Set p = 63/64.
Since a fixed polynomial grows more slowly than an exponential,

    m z^D ≤ O_D(n^(1−p) m^p).

Pad missing child sizes by zeros. By concavity and Jensen the expected
sum of their p-th powers is at most

    3^(1−p) (31/32)^p m^p = ρ m^p,         ρ < 1.

Indeed ρ^64 = 3(31/32)^63 < 1. Thus the expected local bills including
filtering sum to O(n) over all depths. To guarantee correctness off
the promise, truncate at depth n and sort every remaining problem.
On promised inputs the additional expected cost is O(n log(2n) ρ^n)
by the same p-th power bound. Repair is exact regardless of the
quality of the predictions.

## Scope and checks

This is an order promise for arbitrary matroids. A general linear
algorithm would need a way to obtain a suitable layout or a weaker
substitute. We have no such construction for arbitrary orders.

[RunPackets.lean](../../LinearMatroid/RunPackets.lean) proves the
local merge, survival of representatives, the interruption witness,
uniqueness of the charged packet at a gap, and a dyadic geometric
estimate. The full algorithm, general geometric estimates, comparison
bill and probabilistic repair argument are written proofs.
[The finite check](../../scripts/check_run_packets.py) exercises
all 8! orders and 2,000 larger restrictions with small caps.
It uses sorting as an oracle for the grouping step.
