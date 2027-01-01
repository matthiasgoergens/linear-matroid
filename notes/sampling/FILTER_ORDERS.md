# What remains after restriction and contraction answers?

[Disjoint hitting sets](FILTER_HITS.md) give the worst residual minor cost and an exact one-basis recovery criterion.

A restriction reports its minimum basis. A contraction reports the
minimum basis on the uncontracted labels. All queries use the same
hidden strict order on a known matroid M. Allow arbitrary overlaps,
and choose each query using the previous answers. We see the answer
sets alone. In particular the comparison traces of their solvers
are private.

Let W be the union of all contraction winners and Z the union of
all restriction losers. Put A = E − (W ∪ Z). Then

**Every permutation of A is still possible.** More precisely, for
any realised transcript there is one fixed order of W and one of Z
such that the following cheap-first order gives that transcript

    W, any permutation of A, Z.

The residual problem is exactly the ordinary matroid N = (M/W)|A.
This includes its full worst-case comparison complexity and its
entire family of possible answers. There is a short structural test
for choosing a nonadaptive collection of queries which makes this
problem small, given below.

## Moving the certificates

Contraction winners are global winners and restriction losers
are global losers by diminishing returns. Thus W and Z are disjoint.
Start with a witnessing order and retain the internal orders on
W and Z. After the rearrangement each member of W has only lost
predecessors. It still wins in every contraction where it won
before. Each member of Z has only gained predecessors. It still
loses in every restriction where it lost before. The sizes of all
reported sets are fixed by rank, so all reports stay identical.
This also preserves adaptive choices along the transcript.

Fixing known winners and losers preserves greedy on the remaining
minor. Conversely to use a continuation algorithm on an arbitrary
order of N, find any witness to the transcript by free search and
use the displayed extension. Every comparison outside the middle
can be simulated without looking at the new order. This proves
equality of the optimal continuation costs, also for worst-input
expected comparisons. For random queries fix the public choices.
The assertion concerns possible orders, with no claim that a
posterior law on them is uniform.

The same argument works in stages when each stage makes queries
on the current residual matroid, then fixes its certified labels.
Extend an arbitrary final order back through the stages in reverse.
An arbitrary mixed minor query that both contracts and deletes
can give additional information about the middle. Ordinary weight
comparisons outside the reported answers can do so too.

## Exact cost of leaving guesses unresolved

Let d be the largest |B−B'| between bases of N. For a split of A
into P,Q define a = r_N(P), b = r_{N*}(Q). Then

    d = min (a+b).

Indeed the maximum union size of two bases equals r_N(A)+d.
This is also the maximum size of two disjoint independent sets
combined, by assigning the overlap to one set or extending each
independent set to a basis. Here is the two-set union argument.
Take a maximum disjoint pair. Allow swaps of an uncovered element
into either set for one element of that set, keeping independence.
Let P consist of elements uncovered in some reachable state.
At any state each uncovered element is spanned by each set by
maximality. Every other member of its fundamental circuit can
become uncovered by a swap, so the circuit lies in P. Thus swaps
preserve the span of each set's part in P. Both parts span P,
and Q is covered. This attains the upper bound 2r_N(P)+|Q| on
the maximum union. Subtract r_N(A) and use duality.

The following two consequences also apply to N = M with no reports.

* **Prediction.** The optimal worst-case expected number of wrong
  membership bits, allowing arbitrary masks and randomisation, is
  exactly d. Predict Q on the minimising split. Any basis has at
  most a winners on P and b losers on Q. Two bases at distance d
  differ in 2d bits and each is realised by putting it first, so
  the triangle inequality proves the lower bound.
* **Exact recovery.** On the same split, solve the restriction to
  P and the dual restriction to Q in reverse order. The two
  disjoint calls have total rank d. Fix their certified losers and
  winners. The remaining problem has d labels and rank a, hence
  corank b. In particular its own diameter is at most d/2.
  There are no other comparisons. This refines the two calls of
  total rank at most 2d from [basis volume](BASIS_VOLUME.md).
  Their logarithmic basis-count saving remains available separately.

With m = |A|, L = (1+log* m) log₂(2+2 log* m), this gives expected

    O(m + L d (1 + log₂ min(L,m/d)))

further comparisons by the [rank bound](../repair/ROOT_REPAIR.md)
and the ordinary solver, for d > 0. At d = 0 no comparisons are
needed. The initial reports must still be obtained.

## Which queries suffice? A test without orders

Fix a nonadaptive family of restrictions to R and contractions of T.
The worst remaining diameter over transcripts is exactly the maximum
of |B−B'| over pairs of bases of M satisfying both tests

    (B ∪ B') ∩ R is independent                 for every R,
    (B ∩ B') ∪ T spans M                       for every T.

Necessity holds because the restriction answer must contain all the
winners in R of both bases. The contraction answer must be common
to both and spans together with T. For sufficiency put the common
part first, then the two difference sets in either block order, then
the exterior. Keep the first and last blocks internally unchanged.
Each restriction accepts its whole intersection with the union,
then sees the same exterior. Each contraction finishes within the
common part. Yet the two full scans give B and B' respectively.
The tests extend to a family of bases using their union and
intersection and putting any desired basis first after the common
part.

Thus one can design queries by a finite covering problem on pairs
of bases, with no factorial enumeration of weight orders. For
example, for a primal sample S with all single insertions the first
test says that I = S ∩ (B ∪ B') is independent and is a flat of
the restriction to B ∪ B'. Indeed each other label of this union
must extend I independently. Dual samples have the same rule on
the union of the complementary bases. For an independent sample
all these answers together cost expected linear comparisons by
[batched insertions](MASK_BOUNDARY.md). Hence a constant number
of independent primal or dual samples eliminating every pair at
distance above m/(L log₂(2L)), here m = |E|, gives linear expected
comparisons. This criterion is sufficient. [Padding](FILTER_PADDING.md)
limits what these samples can achieve in general.

For exact decoding with no further comparisons one need only test
adjacent bases. If any transcript permits two different answers,
its residual has an exchange between two bases. Equivalently,
for every circuit X and cocircuit Y meeting in exactly two labels,

    some R contains X, or some T is disjoint from Y.

For adjacent bases B, B−x+y the unique circuit in B+y and the
unique cocircuit disjoint from B−x meet in x,y. These are exactly
the two ways the tests can fail. Conversely given X,Y meeting in
x,y, extend X−{x,y} to a basis of the hyperplane E−Y. Add x or
y to get the required adjacent bases. This gives an exact criterion
for a portfolio of possibly overlapping Karger reports.

## Application to the two side answers

In [three-corner repair](../repair/CORNER_LINK.md), take just K from
contracting C and J from deleting D. Here W = K and Z = (E−D)−J.
The diameter d computed **after** these two answers is at most 2k
for k the minimum connectivity separating C and D. In fact for
any separating cut U,V with C in U, the residual rank on A ∩ V
is at most r(V)−|K∩V|, and the residual dual rank on A ∩ U is at
most r*(U)−|Z∩U|. Each is at most the cut connectivity by the
two side bounds. Use P = A ∩ V and Q = A ∩ U above.

Both extremes occur. In the rank-two matroid with independent
C = {a,b} and D = {x,y} a parallel pair in a third direction,
K is empty and J = C. The entire matroid remains. The cut has k = 1
but {a,x} and {b,y} are disjoint bases, giving d = 2. For the other
extreme take a rank-two triangle c,d,u and add v parallel to d.
Let C = {c}, D = {d}. Put v first, then u, then c,d. Now
K = {v} and J = {v,u}. Contracting v and deleting c leaves a
loop d and a coloop u, giving d(N) = 0 although k = 1. Direct
sums scale both examples.

## Verification

[Lean](../../LinearMatroid/FilterOrders.lean) proves that the
three-block order is a permutation and preserves every qualifying
report simultaneously. [Residual correctness](../../LinearMatroid/LocalOrder.lean)
and [certificate soundness](../../LinearMatroid/SeparatedOrders.lean)
are separate lemmas. The diameter formula, covering criteria and
algorithmic bounds above are written proofs.
