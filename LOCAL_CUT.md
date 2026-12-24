# How much does it cost to ignore the interleaving?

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
  [rank-sensitive bound](THEORY.md#verification-and-sampling), the
  extra expected comparisons beyond the block solves are
  O(n + k log(k+1) log(n/k)) for k positive, and zero for k = 0.
  This is linear for k = O(n/(log n log log n)).
* **Fresh partitions.** If at each recursive instance we can get
  k + e ≤ n/96 in expectation and make the prediction in expected
  linear comparisons, [prediction repair by recursion](PREDICT.md)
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

[LocalCut.lean](LinearMatroid/LocalCut.lean) proves the pool bound,
exact recovery and safety on each side, the two-sided miss bound
for a prediction covering the pools, and the numerical orientation
inequalities given the rank identities. The dual interpretation,
flip search, lower bound and comparison accounting above are
mathematical arguments. [check_local_cut.py](check_local_cut.py)
checks all locally maximal cuts up to complement on random binary
examples, including dual padding and exact completion.
