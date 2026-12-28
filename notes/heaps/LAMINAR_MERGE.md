# Repair after branching quotas

Let M be **any** matroid on E, with n labels. Choose a laminar
family containing E and give each set its rank in M as upper quota.
Minimise in strict weight order, breaking ties by label. Let H be
the answer of the [laminar solver](DIRECT.md) and set

    k = |H| − r_M(H).

**Theorem.** Including the relaxation, exact optimisation in M costs
O(n log₂(2+k)) deterministic weight comparisons. The algorithm can
forget the entire comparison transcript of the relaxation. It uses
only H, the quotas and unweighted information about M.

This extends the [nested scan](../boundaries/NESTED_SCAN.md) to arbitrary branching.
The [previous repair bound](LAMINAR_SCREEN.md#local-repair-when-the-count-is-inconclusive)
was expected O(n(1+k)). The new proof also gives an exact local
formula and a transfer rule for overlapping prerequisites.

## The tree

Keep the tight nodes U, those with |H ∩ U| = r_M(U), including E.
Assign every label to its smallest tight node. For a rejection y
assigned to U let C(y) = H ∩ U. The orders giving H are exactly
those putting C(y) before y for each rejection. At rejection some
containing node is full, hence every member of H in the smallest
finally tight node has already appeared. Conversely those comparisons
force every rejection and feasibility lets each member of H through.

Recursively build a binary merge tree at each tight node. Combine
its tight children one at a time in any order, then append its own
H labels one at a time, then its own rejected labels one at a time.
Start with the first available piece and suppress unary nodes.
The empty instance needs no work.

Fix an internal cluster A and write S = A ∩ H, T = A − H.
There are two useful facts.

* Each y in T has C(y) contained in S. All of its tight node's H
  labels were included before y was appended.
* Each rejection outside A has C(y) either disjoint from S or
  containing S. Its tight node is disjoint from A or contains A.

These facts hold because a partial merge takes whole child subtrees
before touching direct labels. A depth-first prefix that also
includes pieces of ancestors' other children can lose the second
property. This is why we merge along the tree.

## Exact price of a merge cut

Use r for rank in M. Put F equal to H together with all tight nodes
disjoint from A. Write W = F − A, Z = E − (A ∪ F) and D = E − T.
Every S precedes every Z. The exact range of |G ∩ A| over true
greedy answers G compatible with H is

    R(A) = r(A) + r(W) − r(F) + r(D) − r(E).                  (1)

Indeed in the restriction to D the S labels win at least r(F)−r(W)
places. Even contracting W first leaves that many winners among S
and each still wins since no Z can precede it. Restoring T cannot
increase the number of exterior winners. This bounds |G ∩ A| below
by r(E)−r(D)+r(F)−r(W). The upper bound is r(A).

Both bounds are attained. Put A first for the upper bound. For the
lower bound put W, S, Z, T in this order. Within each block put H
first. Every rejection in W has all prerequisites there and every
other rejection in the second order comes after all H. The four
blocks give the claimed lower count by rank differences. The orders
may depend on A, unlike the two simultaneous orders for a chain.

Now r(A) ≤ |S|. For whole children use tightness and subadditivity,
then charge one per direct H label. Once direct rejections start,
use the rank of the entire tight node. Also r(W) ≤ |H − A| by
charging the maximal disjoint tight nodes to their H labels and
charging the remaining H labels individually. As F contains H,

    R(A) ≤ |H| − r(F) − (r(E) − r(D)) ≤ k.

A rejected singleton leaf can have deficit one even for k = 0.
Use the trivial range bound one at leaves.

## From ranges to comparisons

Apply the [chain merge](../boundaries/CHAIN_RANGE.md) with all inferred comparisons.
Each child passes a sorted list of globally undecided labels.
Merge by weight and discard newly determined labels. Once the
undecided labels of A are comparable, their number equals the
remaining winner-count range, bounded by (1). At the root it is zero.
Computing the possible bits uses only unweighted rank tests.

Ordinary merging costs at most n plus the sum of (1) over internal
clusters. Alternatively [unequal merging](../boundaries/DELAYED_BOUNDARY.md#comparison-accounting)
costs O(n log₂(2+k)). For input lengths a,b charge a constant times
f(a+b)−f(a)−f(b), with f(s)=s log₂ s and f(0)=0. These charges
telescope except for drops in list length, including drops from
comparisons elsewhere. Before a drop there are at most 2 max(1,k)
labels, so it costs O(log₂(2+k)) per departing label. Each departs
once. All bounds concern comparisons only.

## Overlapping prerequisites

More generally let N be any relaxation with r_M(X) ≤ r_N(X) on
every set. Suppose H is a basis of N and each y outside H has a
known subset C(y) of cheaper H labels spanning y in N. The fundamental
circuit minus y supplies such a set for the optimum of N. Remove
loops of N for free since they are loops of M too.

Take any binary tree on H. Append each y individually just above
the lowest node containing C(y), before merging that node upward.
At every internal cluster A we still have C(y) ⊆ S for y in T.
Among exterior rejections let B be those with C(y) meeting S
but failing to contain S. Define

    p(A) = r_N((H − A) ∪ B) − |H − A|.

Then every compatible true answer satisfies

    r_M(A) − |G ∩ A| ≤ k + p(A).

For the proof enlarge H to F by including every exterior rejection
whose C(y) fails to contain S. Again S precedes Z, so the upper
bound on range from (1) still holds. Here r_M(A) ≤ r_N(A) = |S|
by spanning. In W the added labels outside B are already spanned
by H − A in N. Thus r_M(W) ≤ |H − A| + p(A). Substitute into (1).
Its equality need no longer hold since W may require some S first.

This costs O(n log₂(2+k+max p)) additional comparisons. Only the
rank contribution of the partial intersections matters. For example
arbitrarily many such rejections parallel after contracting H − A
cost at most one extra unit at that cut. Finding a cheap relaxation
with both small nullity and small penalties in general remains open.

## Evidence

[Lean](../../LinearMatroid/LaminarMerge.lean) proves the transfer inequality
and zero penalty under the disjoint-or-containing condition, using
the [rectangle and attainment lemmas](../../LinearMatroid/NestedScan.lean).
The tree construction, compatibility of the extremisers and merge
accounting are written proofs. [The test](../../scripts/check_laminar_merge.py)
checks rank budgets, both attaining orders and their relaxed answers
on random binary instances with branching quotas.
