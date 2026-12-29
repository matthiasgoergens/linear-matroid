# Which pairs of bases fit in one independent batch?

[A robust version](BATCH_COVER.md) allows violations, with a rank charge for covered exchanges. It also characterises the smallest removal making a proposed endpoint reachable.

[Unanswered queries](BATCH_INTERVALS.md) have a separate interval
test that works without guessing the directions.

There is an exact graph test. It gives a way to rule out large
[batch gains](../packets/UNSORTED_ANCHORS.md) without ruling out either endpoint
basis. It also resolves the question of equality with VC dimension.
The seven-element Fano matroid separates the parameters.

Write P for comparisons already learned, oriented from cheap to dear.
For a basis A let E(A) consist of the arcs x → y with x in A, y outside
A and A−x+y a basis. Greedy gives A exactly when the order respects
E(A). Necessity follows by the improving swap. For sufficiency, each
outsider is spanned by its cheaper fundamental circuit partners, so
no outsider wins.

## The test

For two bases A,B put

    J(A,B) = P ∪ E(A) ∪ {x → z | ∃y, x P y and y → z in E(B)}.

**Theorem.** An independent advance batch can change the optimum
from A to B if and only if J(A,B) is acyclic. More precisely its
topological orders are exactly the possible starting orders of
such batches. In particular

    D = max { |B ∖ A| | J(A,B) acyclic }.

This is directional. The new basis's exchange arcs enter through
two-step paths, while the old basis's arcs enter directly.

**Necessity.** Let a,b be the original and advanced positions.
For x P y, advancing y alone gives a(x) < b(y). If y → z belongs
to E(B), then

    a(x) < b(y) < b(z) ≤ a(z).

Thus every new arc is respected by a, as are P and E(A).

**Sufficiency.** Start with any topological order a. Keep all
labels outside B fixed. Move each y in B immediately after its last
P-predecessor in a, or to the front if there is none. Use spare
slots and break ties by a. Every subset is legal since even the
old position of a predecessor precedes the new position of its
successor. For y → z in E(B), all P-predecessors of y are before
z in a, and z is stationary. Hence y now precedes z. This proves
the claim, also when some members of A stay in B.

One short obstruction is especially useful. If

    x → y in E(A),     y P z,     z → x in E(B),

then A cannot go to B. The graph has a two-cycle. In particular a
comparison of y,z kills this ordered pair of bases **whatever the
result** if there is such a witness for each direction. The two
witnesses may be different. For a fixed pair A,B the test takes
only polynomial structural work given a rank oracle. The family of
pairs may still be exponential.

## A binary example with D = 2 and VC dimension 3

Take the seven nonzero three-bit vectors, named 1 through 7, over
the binary field. A triple is a basis precisely when its xor is
nonzero. Impose just

    3 < 1,    3 < 2,    5 < 2,    7 < 4.

Here are witnesses for all patterns on {1,3,7}. Read each string
from cheapest to dearest.

| Selected from {1,3,7} | Order | Basis |
|---|---|---|
| ∅ | 5632174 | 256 |
| 1 | 5631274 | 156 |
| 3 | 5321746 | 235 |
| 13 | 5312746 | 135 |
| 7 | 7564312 | 567 |
| 17 | 7431526 | 147 |
| 37 | 7531246 | 357 |
| 137 | 7314526 | 137 |

The rank bounds VC dimension above by three. For a batch gaining
three winners the two bases must be disjoint. Of the 28 bases only
the following 13 avoid an exchange directly contradicting P.

    135 136 137 147 156 235 236 256 357 367 457 467 567

There are 16 ordered disjoint pairs on that list. Each has the short
obstruction above. For example, for A = 256 and B = 137, take
x = 5, y = 3, z = 1. Indeed 236 and 357 are bases. The old order
requires 5 before 3 and moving 1 alone must keep it after 3.
But the new order requires 1 before 5, which cannot move later.

Two gains are attainable. From 3152674 advance 6 and 7 to the
front to get 6731524. Neither has a predecessor. The basis changes
from 135 to 367. Thus D = 2. Direct sums of t copies with no
cross comparisons have D = 2t and VC dimension 3t. Both upper
bounds follow by restriction to each summand and both lower
bounds by concatenation.

## A converse up to a quantitative loss

Let d be the VC dimension of the compatible bases on n labels.
Although D can be strictly smaller, for d positive we have

    d² = O(n D log²(2n/d)).

In particular **D is sublinear exactly when d is sublinear**.
The logarithmic-scale sufficient conditions for linear comparisons
are still different. The bound leaves open whether d/D is unbounded.

Here is a counting proof. If D = 0, the answer is fixed because
adjacent incomparable swaps connect the extensions and each such
swap is one batch. Assume D ≥ 1. For d < 32D the inequality follows
directly. Otherwise set

    k = ⌊d/(32D)⌋,     m = min(n, ⌈n ln(32n/d)/(k+1)⌉).

For each input, the [unsorted anchor predictor](../packets/UNSORTED_ANCHORS.md)
has a choice of m anchors missing at most d/16 winners. When m = n
the prediction is exact. On a shattered set of size d the Hamming
error is at most d/8. Thus the possible predictions cover the d-cube
by balls of radius d/8. Each ball has at most
(8/7)^d 7^(d/8) elements, by weighting subsets by (1/7)^size in
the binomial formula. The log of the number of predictions is Ω(d).

On the other hand each prediction can be described using only

* the m-element sample,
* the multiplicities with which the m keys and sentinel are used
  as maxima of the n weak predecessor sets,
* the counts of basis winners assigned to each key and sentinel.

The multiplicities determine **which** maximum each set uses.
Indeed any different feasible assignment with the same multiplicities
would have the same sum of true key ranks, while each change from a
maximum strictly decreases that sum. Empty sets use the sentinel.
Once the groups are decoded, the winner counts determine the
canonical basis by minimising the public tie cost within those
counts. No key order is sent.

There are at most binom(n,m) binom(n+m,m)² messages, by stars and
bars. Thus d = O(m log(2n/m)), which implies
d = O(m log(2n/d)). For the last step take m ≥ d directly, or
use log(d/m) = o(d/m) and absorb that term. Finally
m = O((nD/d) log(2n/d)), proving the stated bound. This is a
description argument only. Computing the prediction from comparison
queries still has its own cost.

## Verification

[BatchGraph.lean](../../LinearMatroid/BatchGraph.lean) proves necessity,
sufficiency from a given bounded topological numbering, and the
short obstruction. The exchange relations are parameters. The
graph proof needs only the bipartite direction of the new relation.

[FanoBatch.lean](../../LinearMatroid/FanoBatch.lean) uses kernel computation
for the finite exchange tables and checks the obstruction for any batch
between listed bases. It verifies the eight witness orders, and both
endpoints, gain and absence of predecessors for the two promoted
labels in the lower bound. The vector interpretation, exchange
optimality criterion, direct sums and counting converse above are
written arguments.

[scripts/check_batch_graph.py](../../scripts/check_batch_graph.py) also enumerates all 525
compatible Fano orders, using binary greedy directly. It compares all
126 reachable ordered basis pairs with the graph test, and checks
3,045 ordered pairs on 200 small random binary instances.
