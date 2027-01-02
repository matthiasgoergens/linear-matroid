# How much does it cost to ignore the interleaving?

[Five calls spend three cuts](../repair/DIAGONAL_REPAIR.md) lowers the sufficient interaction exponent from √32 to 4√log₂ 3 by averaging the same future cut across all descendants.

[Overlapping envelopes](ENVELOPE_COVER.md) give an interleaving bound after arbitrary comparisons via fractional covers.

[Interleaving diameter](../general/PACKED_FUTURE.md#a-sharp-interleaving-bound)
is at most 2K. Thus concatenating blocks in any public order gives
a basis with at most 2K misses. Disjoint parallel pairs show the
factor two is sharp for arbitrary concatenation.

[Merging competing packets](../rivals/PACKET_RIVALS.md) uses sampled
contractions to discover small groups, with an O(d³) approximation
to the best maximum connectivity of unions of groups of size at most d.

[Depth of direct-sum packings](PACKING_DEPTH.md) refines the
iterated-logarithm bound by combining low-connectivity cuts with
an order code that pays according to each block's size.

Fix an arbitrary matroid M on n labels, with rank function r and
rank d = r(E). Partition E into blocks. We want to predict d labels,
scored by the number of true minimum basis elements missing.
The prediction may be dependent. Break weight ties consistently.

Imagine that comparing labels in different blocks is forbidden.
Even if we could sort each block for free, what would we lose?

For a union R of whole blocks, let T be its complement and put

    λ(R) = r(R) + r(T) − d,       K = max_R λ(R).

**Theorem.** The smallest worst-input expected loss under this
restriction lies between K/2 and K. The upper bound is deterministic
and uses just one minor optimisation per block. The direction, the
minors and a padding rule can all be chosen before seeing weights.
In fact **any** cut for which moving one block cannot increase λ
gives loss at most its own λ. Strictly improving flips terminate
after at most n moves, using only unweighted ranks.

Thus even a long list of interdependent blocks can be handled by
paying for a single cut. The theorem applies to arbitrary matroids.
It does not bound K for an arbitrary partition.

## Why some loss is inevitable

Fix all within-block orders. For a maximising cut, compare two
inputs, one putting R first, the other putting T first, keeping
the order inside each side fixed. The first optimum takes r(R)
from R and the second takes d − r(T). Their distance is at least K.
In fact it is exactly K since moving a side earlier can only add
winners on that side. Both inputs give identical comparison transcripts
for each fixed random seed. By the triangle inequality for half the
symmetric difference, one input costs at least K/2 in expectation.

Both constants are attained or approached. With singleton blocks
in a rank-one uniform matroid, K = 1 and the best expected loss
is 1 − 1/n by uniform guessing and averaging. Two labels attain 1/2.

## Local construction

Fix a locally maximal cut of value k. Describe the computation on
T, with the same rule on R. For each block A in T, solve on A
after contracting R and deleting T − A. Put the resulting labels in
a pool P_T. A contraction by a dependent set is allowed.

The key inequalities for each block are

    p_A = r(R ∪ A) − r(R) ≤ r(T) − r(T − A) = q_A.

The inequality is exactly the stopping condition for the flip of A.
Summing q_A gives at most r(T). Indeed, add blocks one by one in
any order. Each rank increment is at least the increment q_A from
adding that block last. Hence |P_T| ≤ r(T).

Let H_T be the true optimum on T after contracting R. We have

    H_T ⊆ P_T,           H_T ⊆ G,

where G is the global optimum. The first inclusion drops competitors
in T outside the block. For the second, every globally cheaper label
is either contracted or cheaper in T. Both follow from decreasing
rank increments. As |H_T| = d − r(R), the pool has at most k extras.
Also H_R and H_T together contain exactly d − k genuine winners.

### Choosing the direction

There is a subtlety. The two pools together could have more than
d labels. Trimming might lose genuine winners. Instead compute
their **sizes** first. The same cut is locally maximal in the dual
since connectivity is unchanged. In the dual the pool contribution
of A is

    p*_A = |A| − r(T) + r(T − A) = |A| − q_A.

Consequently p_A + p*_A ≤ |A| block by block. Either the primal
pools together fit in d places or the dual pools fit in n − d.
Use a fitting direction, solve only its block problems and pad to
the required size arbitrarily. If using the dual, reverse the order
including tie breaks and complement the padded prediction. The number
of misses is unchanged by complementation for equal-sized sets.
This proves the upper bound. As a byproduct every local maximum has
value at least K/2.

If local solutions of the right sizes have a total of e misses, the
same proof gives loss at most k + e. Each lost local winner can
remove at most one of the guaranteed labels.

## Two routes to exact answers

* **One partition.** Work in the primal. Solve on each P_T in M/R
  and symmetrically on P_R. These recover the H sets exactly since
  they contain the entire optimum of the corresponding side problem.
  Each solve has corank at most k. Contract their union in M and
  solve the remaining rank-k problem on the remaining labels,
  including labels outside the pools. By the
  [rank-sensitive bound](../../THEORY.md#verification-and-sampling), the
  extra expected comparisons beyond the block solves are
  O(n + k log(k+1) log(n/k)) for k positive, and zero for k = 0.
  This is linear for k = O(n/(log n log log n)).
* **Fresh partitions.** If at each recursive instance we can get
  k + e ≤ n/96 in expectation and make the prediction in expected
  linear comparisons, [prediction repair by recursion](../repair/PREDICT.md)
  gives expected linear comparisons. The lower bound applies to a
  fixed partition chosen without weight information. It need not
  hold after comparisons that constrain interleavings.

For example, take columns in pairs (e_i, e_i + v) over the binary
field with a common extra coordinate v independent of the e_i.
Any nonempty collection of j pairs has rank j + 1. With at least
two pairs, every nontrivial cut of pairs has k = 1, although the
sum of individual pair connectivities equals the number of pairs.
Conversely, for the uniform matroid of rank n/2 on even n, any
partition with block sizes at most b has a union within b of half
by taking successive blocks. Thus K ≥ n/2 − b. Even this easy
selection problem requires some way to learn across blocks.

## Checks

[LocalCut.lean](../../LinearMatroid/LocalCut.lean) proves the pool bound,
exact recovery and safety on each side, the two-sided miss bound
for a prediction covering the pools, and the numerical orientation
inequalities given the rank identities. The dual interpretation,
flip search, lower bound and comparison accounting above are
mathematical arguments. [scripts/check_local_cut.py](../../scripts/check_local_cut.py)
checks all locally maximal cuts up to complement on random binary
examples, including dual padding and exact completion.

## After adaptive comparisons

Suppose comparisons so far give a partial order. We may already have
compared labels from different blocks. How much error is still inevitable
if we stop here? Use **windows** in a possible increasing order.
Each window consists of two consecutive lists A,B that can trade places,
keeping their internal orders. Require disjoint windows. Unchanged
stretches can be windows with B empty. All swaps can then be made
simultaneously since the only changed comparisons are within windows.

Let C denote the entire cheaper prefix before a window. Its contribution is

    w(C,A,B) = r(C ∪ A) + r(C ∪ B) − r(C) − r(C ∪ A ∪ B).

This is connectivity in the minor on the window after contracting C.
Let W be the largest total contribution of any such sequence of windows.

**Transcript bound.** Any fixed-size prediction of d labels has at
least W/2 misses on some completion. The same holds in expectation
for a random prediction based only on this transcript. To see it,
pair a maximising completion with the one reversing all its windows.
Across the two inputs, the optimum takes r(C ∪ A) − r(C) labels
from A when A goes first and r(C ∪ B) − r(C) from B when B goes
first. The prediction can cover at most its size in this window
among these two disjoint demands. Sum and subtract d. The increments
r(C ∪ A ∪ B) − r(C) telescope to d, leaving W misses across the
two inputs. The two inputs are fixed independently of the prediction.
[WindowLoss.lean](../../LinearMatroid/WindowLoss.lean) proves this inequality
for arbitrary lists of window pairs, including the rank submodularity
step. Being consistent with the transcript is a premise of the application.

W is computable for free in our model. Use longest paths from the
empty ideal to E in the following acyclic graph of down-closed sets.
From C, add nonempty A ∪ B disjoint from C at the indicated cost
when C ∪ A, C ∪ B and C ∪ A ∪ B are ideals and A,B are disjoint.
These conditions permit both orders by taking linear extensions
inside A and B. Conversely every reversible window gives such an edge.

In particular W decreases weakly as we learn comparisons, and W = 0
exactly when the answer is forced. Indeed, linear extensions are
connected by adjacent incomparable swaps (bubble each desired next
element to the front of the remaining list). Any swap changing the
answer is a positive window of two singletons. A positive total in
turn gives two different answers by the bound.

For example, take m parallel pairs in direct sum, with both members
of each pair known cheaper than all members of the next. A single
reversible window gains at most one. The sum gains m. In the opposite
direction, impose only a_i < b_j for all distinct indices i,j on
pairs {a_i,b_i}. Every label is undecided, yet at most one b_i can
win, since two reversals would form a cycle. Here W = 1. Each
positive window has to put some a_i and b_i on opposite sides,
and the cross inequalities forbid splitting two such pairs either
in one reversible window or in separate windows.

This is a bound on stopping at a given transcript. An adaptive
algorithm can continue comparing. A comparison lower bound would
also have to control how quickly the algorithm can reduce uncertainty.

[Hierarchical parallel pairs](WINDOW_GAP.md) show that this window
bound can underestimate minimax prediction loss by an unbounded factor.
