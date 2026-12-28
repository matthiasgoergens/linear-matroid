# Choosing two cuts independently at every merge

[Winner count ranges](CHAIN_RANGE.md) give a deterministic merge
bound. Once the unsettled labels in a region are comparable, their
number equals the range of possible winner counts in the region.

Work with an arbitrary matroid M, a strict cheap-first order and any
partial order already learned about it. All structural search is free.
For a set A write B for its complement. Choose C inside A and Z inside
B such that **every c in C is known cheaper than every z in Z**. Either
set may be empty. Put D = B − Z. Define

    p(A) = max [ r(D ∪ C) − r(D) ]

over such choices. Define q(A) the same way in the dual with the order
reversed. The maximisers can be unrelated. Set

    w(A) = |A| − p(A) − q(A).

**Theorem.** For any full binary tree on the n labels, exact optimisation
costs, beyond the initial comparisons, at most

    O(n + Σ_A w(A))  and also  O(n log₂(2 + max_A w(A)))

expected comparisons on every input. Take the better bound. In
particular it suffices to prepare a partial order in expected linear
comparisons such that some tree has expected linear total width.
We can minimise that total by unweighted search after preparation.

Taking C = A, Z empty in each polarity recovers the ordinary
[connectivity bound](BOUNDARY.md). Always 0 ≤ w(A) ≤ λ(A).
At the root w is zero. The gain over connectivity can be large.
For example, in a uniform matroid of rank n/2, learn the cheap half H
by selection. For any A use C = A ∩ H, Z = B − H and reverse the
roles in the dual. This gives width zero even at a balanced cut
with λ = n/2. For A meeting both halves equally at this cut, improving
only one polarity still leaves n/4. Here the answer was already known.
The point of the example is to distinguish the parameters.

## Why a cut works

Imagine scanning A after contracting D. Stop immediately before the
cheapest z in Z, or scan everything if Z is empty. Each accepted item
is a global winner. Its test included every cheaper label in the
ground set, so success survives removing the extra competitors.
The scan reaches all of C and hence accepts at least r(D ∪ C) − r(D)
items. In the reversed dual we certify global losers. These certificates
are disjoint, proving nonnegativity.

The difficulty is to run this test cheaply higher up the tree. The
child may have fixed a winner that fails the parent's pessimistic test.
We do not even know how to interleave the child winners with the
remaining labels. The following accounting handles both issues.

## Forgetting the order of all fixed labels

At A inherit global winners F, global losers J and a sorted unresolved
list L, partitioning A. At leaves start with the singleton unresolved.
At a merge obtain L by merging the two child lists. Use the following
scan for winners.

1. Contract D ∪ F.
2. Scan just L in increasing order up to the same stopping point.
3. Add its accepted items to F.

Run the dual scan on the same input lists with F and J exchanged,
then remove both batches of new decisions from L.

**Soundness.** In M/F with J deleted the optimum is the old optimum
minus F, since these fixings agree with it. At each tested label the
scan conditions on at least all cheaper remaining labels in that minor.
Diminishing returns proves the claim.

**Count.** First imagine scanning all of A over D ∪ F to the stopping
point. This accepts at least

    r(D ∪ F ∪ C) − r(D ∪ F) ≥ r(D ∪ C) − r(D) − |F|.

None of these new winners is in F, since those are loops after
contraction. None is in J, since even this test certifies global
membership. Dropping F and J from the scan can only preserve these
acceptances, by comparing the sets of cheaper predecessors. Thus
the old and new winners together number at least p(A). Apply the
same proof in the dual for q(A). At most w(A) items remain.

This is why **no consistency condition between choices at different
nodes** is needed. The argument preserves a count even when the
identities obtained by a fresh scan would differ.

## Comparison accounting

Fix all cuts before running the tree. Obtain all stopping keys by
two batches of [set extrema](../../THEORY.md#verification-and-sampling),
one per direction, with O(n) queries on n keys in total. This is
the only randomised ingredient. Use formal endpoints for empty sets.
Linear merges and linear scans cost O(n + Σ w), since a child list
is used once. The rank tests themselves require no comparisons.

Alternatively find each stopping position by binary search. For lists
of lengths a ≤ b, merge in O(a log₂(1+b/a)) comparisons for a positive,
zero otherwise. For instance insert the median of the shorter list by
binary search in the longer, and recurse on the two halves. At depth
j the cost is O(2^j log₂(1+b/2^j)) by concavity, and summing up to
floor(log₂ a) gives the bound by a geometric series with a linear factor.
With f(s) = s log₂ s and f(0) = 0 this costs at most a constant times

    f(a+b) − f(a) − f(b).

The child terms cancel on summing. At a node retaining u labels
we pay f(a+b) − f(u), at most O((a+b−u) log₂(2+max w)) since
a+b ≤ 2 max(1,max w). Each label retires once. The binary searches
fit the same total bound. If the stopping keys are already available,
both traversals are deterministic.

## Applying this to a laminar prediction

Let H be the [rank quota answer](../heaps/LAMINAR_SCREEN.md). At a tight node
A use C = H ∩ A. Delay precisely the outside targets assigned to
strict ancestors of A. They are all dearer than C. D consists of
the maximal disjoint tight subtrees outside A and the remaining
outside sources. Thus r(D) ≤ |H − A| by subadditivity, while D ∪ C
contains H. Even using ordinary connectivity on the dual side gives

    w(A) ≤ r(A) + r(D) − r(D ∪ C) ≤ |H| − r(H).

This holds simultaneously at every tight node. The first bound can
be evaluated locally even when the second is large. The special
stopping keys here are ancestor minima computable by one tree pass.
For a binary refinement one must pay for the extra nodes too.
The estimate alone does not improve [prefix repair](../repair/PREFIX_REPAIR.md)
for constant nullity, and large nullity need not give small widths.

## Scope of verification

[DelayedBoundary.lean](../../LinearMatroid/DelayedBoundary.lean) proves the
single-cut greedy sandwich and width, persistence for compatible cuts,
the count after arbitrary inherited winners (`independentCuts`), and
the soundness and inclusion for scanning only the live labels
(`simulate`). The last inequality combining the two counts is
`both`. Duality, the tree algorithm, its cost, and the quota application
above are written arguments. The Lean lists run expensive first so the
tail contains cheaper items. No general linear-cost preparation is known.
