# Two ways past the small-restriction obstruction

[Improved pivot bound](../repair/REPAIR_FRONTIER.md) gives O(n + d b log₂(2b))
expected comparisons with b = 1 + log₂(1 + log₂ n).

The [binary examples](../lower-bounds/COVERS.md) defeat one specific way of obtaining
certificates. They also suggest a positive result. A different argument
gives an expected linear algorithm for arbitrary laminar matroids, using
only one direction of soft certification. These are derivations in the
comparison model. No priority claim is intended.

## 1. A single global weight pivot

Let R be the rank. For 0 < R < n choose the R lightest items L by linear
selection and put H = E − L. Greedy splits exactly into a minimum basis
of M|L and a minimum basis of M/L on H. We may contract all of L here
because we also solve L and lift using a basis spanning it. Contracting
an arbitrary unknown part of an optimum would need a different argument.

Define the **deficit** d = R − r(L). The first problem has corank d.
The second has rank d. Thus [sampling and duality](../../THEORY.md) give

    O(n + d log(d+1) log(n/d))

expected comparisons, interpreting the second term as zero for d=0.
Indeed the smaller rank parameter of each child is at most d, and for
0 < s ≤ d ≤ n/2 one has s log(n/s) = O(d log(n/d)).
The inequality d ≤ n−R follows by adding the elements of H.

Consequently a sufficient uniform condition is that every R-subset has
nullity O(n/(log n log log n)). No guarantee for the minors is needed.
If a particular input meets the condition, it enjoys this running time
even when the matroid has other R-subsets of much larger nullity.
For the binary obstruction every R-subset has nullity O(√n). **The very
same family has a linear expected comparison algorithm on every order.**
The successful step uses the weights to select the restriction and the
order between the two blocks to justify contraction. Merely collecting
rejections from both restricted halves would lose that information.

## 2. One-sided certification suffices

**Lemma.** Work in a minor-closed class, with a uniform algorithm on
every member. Suppose whenever R ≥ n/8 a procedure using expected O(n)
comparisons certifies at least R − n/16 members of the maximum basis.
Then maximum basis has a Las Vegas expected O(n) comparison algorithm
on the class. The class need not be closed under duality.

In fact the proof needs the procedure only for ranks above the threshold
and only a fixed positive fraction of the ground certified there.
For exclusions instead of inclusions, apply the theorem to the dual class
with reversed order. A one-sided primitive available only for a single
instance, with no corresponding guarantee on its minors, is insufficient.

    solve(M):
        n, R = ground size and rank
        if R == 0: return empty set
        if 8*R >= n:
            I = certified members of the maximum basis
            return I union solve(M/I)
        choose a uniform subset S of size t = floor(n/2)
        F = solve(M restricted to S)
        U = all x not spanned by members of F heavier than x
        return solve(M restricted to U)

Use the fixed strict order throughout. In the first branch contraction is
safe and the remaining size is at most 15n/16. In the second branch,
the [set-maxima filter](../../THEORY.md) costs expected O(n) comparisons.
A rejected item is spanned by heavier items, which rules it out globally.
Among S exactly F survives. Thus |U| ≤ n−t+R < n even in the worst case
since 0 < R < n/8. Both children are strictly smaller.

**Fixed-size sampling proof.** For each x outside S,

    x ∈ U  iff  x ∈ opt(S ∪ {x}).

The heavier members of F span the heavier sampled elements. Double count
pairs (S,x) with x outside S satisfying this equivalence. For each set T
of size t+1 there are exactly r(T) such pairs giving T, one for each
x in opt(T). Therefore

    E|U| = E[r(S)] + (n−t)/(t+1) · E[r(T)]
         ≤ R(n+1)/(t+1) ≤ 2R.

Hence the sum of child sizes in expectation is at most t + 2R ≤ 3n/4.
No independence between the two child instances is needed. Use fresh
randomness for each recursive call. For local expected cost ≤ cn,
strong induction bounds the expected total cost by

    cn + 16c · (15n/16) = 16cn.

The output is always correct. In particular, this avoids the logarithmic
number of near-rank-sized sorting costs in recursive refinement. It pays
for the sample solve recursively and uses the certificate when sampling
would stop making progress.

## 3. Application to a branching family

A laminar matroid has capacities on a family in which every two sets are
nested or disjoint. An independent set meets each capacity. The inclusion
tree can be supplied, or found by free search. Add a root of capacity n
if missing and singleton leaves where needed. Remove redundant duplicates.
There are O(n) nodes since each nonsingleton then has at least two children.
See [Fife and Oxley, Laminar Matroids](https://www.math.lsu.edu/~oxley/LaminarMatroids_revised.pdf).

This class is minor-closed directly. For a contraction of an independent
I, subtract |A ∩ I| from each capacity on A and remove I from its domain.
For deletion remove the deleted elements from the domains. Equal domains
take the smallest bound. For a dependent contraction use a basis of the
contracted set and delete the remainder.

### Exact reference execution

Place each leaf in a min-heap. Bottom up, meld the child heaps and pop
minima to enforce the node capacity. This yields a maximum basis.
For any weight threshold, the number of strictly heavier survivors at
a node equals the rank there of the heavier elements. At a leaf the claim
is immediate. At an internal node both counts are the sum of child counts
capped at the node capacity. This holds because the children are disjoint
and an independent set can always be trimmed to the cap. Taking all
thresholds proves the claim by greedy. In particular the final size is R.

### Replace the reference heaps by meldable soft min-heaps

Follow the identical tree and pop counts. The sizes are determined by the
unweighted capacities. There are n insertions, fewer than n binary melds
and at most n pops, each implementable by find-min and delete. Use
[Chazelle's meldable soft heap](https://www.cs.princeton.edu/~chazelle/pubs/sheap.pdf)
with a fixed sufficiently small error. For example, if the guarantee is
ε times the total operation count, use ε = 1/128 with at most 8n operations
including heap creation. The total time for the heap operations is O(n)
and final resident corruption is at most n/16. Identify final uncorrupted
residents by inspecting the stored effective keys against their originals,
using at most n further comparisons. In a version with corruption marks
one can just inspect the marks. Do this before any destructive enumeration.

**Why are these certified?** At every node and threshold a, the count
of soft effective keys ≤ a is at most the hard count. This holds for
singleton inserts. Meld adds the two counts in the reference execution,
while any key raises can only lower the soft count. Each pop reduces
each count by one if positive, again allowing further soft raises.
If a final uncorrupted item x was popped in the hard execution, immediately
after that pop the hard count at threshold x was zero in that subtree.
But x was present there, and its effective key could never have exceeded
its original key since it is uncorrupted at the end. Contradiction.
This argument uses distinct labels in the total order and monotone
effective key increases. It does not bound cumulative corruption.

Thus at least R − n/16 true members are certified, at linear comparison
cost. Apply §2. **Every laminar matroid and every dual of a laminar
matroid admits expected linear comparisons.** For the dual complement the
answer with reversed order. This proof needs no way to reverse the meld
tree. The only randomness needed is in the sample and set-maxima algorithm.
This is a statement about comparisons, including the comparison cost of
the recursive filter. Arbitrary reconstruction of a representation and
all unweighted work are free in this model.

### Replacing the leaves by other solvable matroids

Take disjoint blocks with matroids having uniformly linear expected
solvers. Form arbitrary direct sums and rank truncations above them in
a tree. Solve each leaf block once and retain its optimum basis.
An element rejected in a block was spanned by its heavier block elements.
That dependence persists in direct sums and rank truncations, by the rank
formula min(cap, old rank). It therefore stays rejected at the root.
After restriction to the retained elements every leaf is free, leaving
a laminar instance. Total expected comparisons are linear by additivity.
For example the leaves can be graphic, cographic, or from §1. A chain of
truncations above a single block can be handled by selection alone.

## Scope of the mechanisation

[Progress.lean](../../LinearMatroid/Progress.lean) checks the count inequalities,
the strict decrease, the numerical fixed-sample bound and the budget step.
It does not formalise the sampling bijection, the probabilistic recurrence,
the complete soft heap, or the tree-to-matroid theorem. Those arguments
above use the established set-maxima and meldable soft-heap results.

### Small checks and a useful pitfall

Run `python3 scripts/check_upper.py` (Python 3.9+). It checks 3,840 sample cases
across all binary 2 by 4 representations and 14,580 two-child tree cases
against brute force. It is a check of the argument, not an implementation
of the data structure.

The first test model for the tree mistakenly reset effective keys when
melding. This fails even on leaves of weights 1, 4 in one block and 2 in
another, with both child and parent capacities one. Keeping 1 over 4
in the left child requires raising it to at least 4. If it then lost that
raise, the parent could pop 1 and falsely certify 2. With the raise
preserved, retaining 2 in that case requires raising 2 as well. The
corrected checker propagates lower bounds on effective keys through melds.
Anonymous counters in a batch implementation likewise have to stay attached
to their effective key groups.
