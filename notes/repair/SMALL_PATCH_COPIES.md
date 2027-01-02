# Three copies survive local pruning at an optimal block size

[Solving one order](ORDERED_REPAIR.md) avoids the duplication here by changing the partition and its maximising cut together.

The [first duplication example](CUT_COPIES.md) left two obvious
ways to avoid the example. Minimise the maximum connectivity over
partitions, and [solve local patches](../cuts/PATCH_COVER.md) before
sampling. Here is what those precautions can and cannot guarantee.

Fix a matroid F on a ≥ 2 labels, a rate 0 < p < 1/a, a block size
b ≥ 2, and ε > 0. There are arbitrarily large examples with the
following properties. All orders are strict. Write λ for connectivity.

* Every set of at most b labels is independent and coindependent.
  Indeed the connectivity of a cut is at least the smaller of d
  and its smaller shore size, for an arbitrarily large d ≥ b.
* **Every** partition into blocks of size at most b has the same
  maximum block-union connectivity K, here equal to the rank.
  We can make K/n arbitrarily small.
* For one displayed optimal partition into b-label blocks,
  **every maximising split** in [diagonal repair](DIAGONAL_REPAIR.md)
  leaves two samples and the residual that simultaneously preserve
  every nontrivial union X of a prescribed coarsening into a groups,

      λ_child(X traced to child) = λ_parent(X) = d + λ_F(I),

  where I indexes the groups in X. This happens with probability
  at least 1−ε for each chosen split, even after arbitrarily many
  local endpoint reductions of size at most b in all three children.
* For **each other** partition of the allowed size there **exists**
  a maximising split with this property. The fixed test sets need
  no longer be unions of those other blocks.

The last two quantifiers differ. We do not rule out jointly choosing
a partition and a favourable maximiser. The pruning claim concerns
fixings certified by the two local endpoints, including arbitrary
overlapping patches and adaptive repetition. It does not concern
all inferences obtainable by combining comparison transcripts.

## The construction

Use m anchor classes per group and L labels per anchor class. Make
one block per anchor label by adjoining b−1 copies of that group's
core element of F. Each group now has mL blocks. Give every anchor
class rank one, independently of everything else. On core copies
use the rank of the represented subset in F. Call the sum f,
with total D = am + r(F). Use the matroid N of rank function

    h(S) = min(|S|, f(S)+d).

This is elongation by d. A label raises rank if the old nullity
is below d or the old rank increases. Both conditions decrease
under inclusion, which proves diminishing returns.

Take d large, then m large, then L large. Put q = d+1+b.
Order q core copies from each group before all other labels.
The rest of the order is arbitrary. Take L ≥ max(2b,d+1)
and enough labels that n ≥ D+2d. Every set S either has old
nullity at least d or leaves a spanning complement in f. Indeed
if it contains an entire anchor class or all copies of one core
element, it has at least d dependencies. Otherwise the complement
represents everything. Thus a shore of size at most d is free
and its complement spans in h. When both sizes are at least d,
the two h ranks sum to at least D+2d. If neither side is free
use subadditivity of f. If one side has nullity below d the other
side spans in f, so use the sizes and n ≥ D+2d.

## Why all partitions are optimal

Choose a large integer t ≥ q. We want each shore to receive at
least one member of each anchor class and t core copies per group.
In the displayed partition this holds for any split dividing every
anchor class, provided m(b−1) ≥ t. Both shores then span in h,
giving the absolute maximum D+d. Conversely a maximiser has two
spanning shores, so it must divide every anchor class.

For an arbitrary partition with block size at most b, request two
distinct blocks per anchor class and 2t distinct blocks per core
group, with all requests disjoint. Each anchor class has at least
2b labels and each group has at least 2tb core copies for L large.
We can give each request b private witness labels of its type.
Any k requests therefore touch at least k blocks. Hall's theorem
assigns the requested blocks injectively. Put half of each type's
assigned blocks on each shore, then distribute the rest arbitrarily.
This proves optimality and gives the promised split. The construction
also gives K/n = (am+r(F)+d)/(amLb), tending to zero with L.

## The samples and the residual

The opposite shore spans, so the primal pool is empty. In either
shore T every core label is in the dual pool. To see this, consider
a block A in T. After removing A there are still at least d+1
core copies per group. On adding back any part of A the old nullity
therefore stays at least d. Each core label in A is already spanned
in f, hence also in h. So none can win in the contraction by T−A.
Its local reversed-dual answer includes all of them.

The two sample tasks are ordinary restrictions of N to samples
from these pools. Call a restriction rich if it retains at least
q core copies per group. Each of the 2a shore-group counts has at
least t Bernoulli trials, so for sufficiently large t both samples
are rich except with probability ε/2. For instance partition t
trials into q batches and require one hit in each.

Among the aq initial labels the expected number sampled is paq.
Since ap < 1 and b is fixed, for large d this is below d by
Ω(d). Its variance is O(d) under independent coins. Hence except
with probability ε/2 fewer than d initial labels were sampled.
Even separate Bernoulli laws coupled across shores suffice by
bounding the variance of their sum by twice the sum of variances.
Each initial label then faces fewer than d earlier sampled winners,
so raises h and survives. Only losers are fixed. The residual is
another rich restriction. Choose d first for this estimate, then t
for the sample estimate, then m and L as above.

## What local solves can still do

In a rich restriction consider any set A of size at most b.
Its restriction is free, so no loser can be certified from it.
Outside A every core group still has at least d+1 copies. Thus in
the contraction by the exterior the rank increment on any subset
of A is exactly the number of newly represented anchor classes.
The only forced winners are one per anchor class wholly inside A.
Any subset of these winners can be contracted.

Contracting k such anchors subtracts k from the old rank and size
on sets containing the contractions. The new rank is again an
elongation by d, now with the remaining copies of those particular
anchors treated as loops in f. No core copy is lost. This proves
the invariant for arbitrarily many further endpoint reductions.
At the root even these anchor contractions are impossible.

In each resulting minor write u and v for the numbers of remaining
nonloop anchor classes on the two sides of a group cut I. The
two ranks and total rank are exactly

    u + r_F(I) + d,   v + r_F(complement of I) + d,   u + v + r(F) + d.

The anchor terms cancel. This proves simultaneous equality of
all the claimed cut charges. If F has a loop, contracting d of
its core copies absorbs the elongation. Restricting to one other
copy per group recovers F. One may always adjoin a loop initially.

## How to beat this example

Here the unweighted presentation itself gives an elementary
algorithm. Find the cheapest representative of each anchor class
and core group. Solve F on the core representatives. Together
with the anchor minima its winners are precisely the old greedy
answer for f. Add the first d old losers by linear selection.
The rank increment formula proves correctness. This costs O(n)
comparisons if L is chosen at least log₂(2a), even sorting all
core representatives. Thus a solver detecting elongations avoids
the difficulty entirely. Also a low-rank algorithm could skip
this particular split. This is a limit on a proposed one-step
accounting improvement, not an optimisation lower bound.

[Lean](../../LinearMatroid/SmallPatchCopies.lean) checks the rank
arithmetic for connectivity, maximality, patch closure, copied
cuts and minor recovery, plus the counting inequality for Hall.
The construction, matching, order and probability arguments are
written proofs.
