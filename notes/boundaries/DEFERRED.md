# How much order does a reusable summary need?

For the [two-star example](BOUNDARY.md#4-an-unordered-summary-can-still-encode-a-sort)
there is an exact answer in terms of the partial order learned so far.
The bound below is for a fixed cut. An algorithm allowed to regroup the
edges by leaf can just solve the original problem in 2n−1 comparisons.
All logarithms are base two. This is a mathematical argument.

## The interface

Fix n ≥ 1 and distinct keys, with ties broken by label if necessary.
Preprocess the first star a using pairwise comparisons. Retain its
labels and the comparison transcript, including any consequences by
transitivity. An arbitrary second star b then arrives. Return a maximum
spanning tree. The parameter q bounds the number of **additional a-to-a
comparisons** in the worst case, on every continuation. The algorithm
may also use comparisons involving b. We count those separately.

Let P be the partial order on a after one possible preprocessing
transcript. Its width w is the largest size of a subset with no two
members yet comparable. All linear extensions of P follow the same
transcript. We allow the decoder to see the full transcript, which can
only help compared with sending a smaller message.

**Theorem.** At this transcript the optimal worst-case number of further
internal comparisons is exactly w−1. The upper bound simultaneously
uses at most 2n−1 comparisons of all kinds during the continuation.

**Upper bound.** Compare each pair of incident edges a_i,b_i. Keep
the larger edge. To connect the two hubs, add the largest of the n
smaller edges. Among indices where a_i was smaller, discard any a_i
known to be dominated by another a in this subset. Only the maximal
elements remain. They form an antichain, so finding their maximum
costs at most w−1 internal comparisons, zero if the subset is empty.
Find the largest remaining b separately and compare the two candidates
if both exist. The entire second step uses at most n−1 comparisons.
This counts weight queries. One need not compute the width.

**Lower bound.** Take a maximum antichain S. Set b_i above the entire
first star for i in S and below it otherwise. All comparisons involving
b have answers independent of the order on a. The unique doubled leaf
identifies the largest a in S. Even a comparison with some other a
outside S cannot help on the following restricted set of inputs.

Put all strict predecessors of S first in increasing order, then S in
any order, then everything else. The predecessors form a down-set
disjoint from S, and no member of S precedes one of those predecessors.
Fix linear extensions within the first and last groups. Thus every
permutation of S is possible, with all comparisons except those within
S fixed. Finding its maximum requires w−1 comparisons, since every
nonwinner must have lost. This proves equality.

## Preprocessing versus later queries

For 0 ≤ q ≤ n−1 put w = q+1. The optimal deterministic worst-case
preprocessing cost is

$$
                  \Theta\bigl(n\log(n/w)\bigr).
$$

At w=n this means zero. The proof also gives the explicit bounds

$$
 \max\{n-w,\ \log(n!)-n\log w\}
 \ \le\ C(n,q)\ \le\
 \sum_{j=1}^{w} \lceil\log(m_j!)\rceil + O(n-w),
$$

where the m_j are as equal as possible and sum to n.

* **Construction.** Partition arbitrarily into w groups and sort each
  separately with merge sort. The order is a union of w chains.
  Any requested subset contributes at most one candidate per chain.
  A group of m ≥ 2 costs at most m ceil(log m) comparisons, which is
  log(m!) + O(m−1) by the integral bound on log(m!). Singletons are free.
  For w ≥ n/2 exactly n−w disjoint pairs suffice. For w < n/2 the largest
  group has size at most 2n/w.
* **Lower bounds.** A comparison can merge at most two components of
  the undirected comparison graph. Distinct components give incomparable
  representatives, so each transcript needs at least n−w comparisons.
  Also a poset of width at most w has at most w^n linear extensions.
  Successively remove a minimal element, with at most w choices each
  time. Thus at least n!/w^n transcripts are needed. The logarithmic
  bound is at least n log(n/w) − n log e. When n/w is bounded, n−w
  suffices by log(n/w) ≤ (n−w)/(w ln 2).

In particular a budget of one deferred comparison handles the special
two-index tests of the earlier example with no preprocessing. Requiring
that budget on **all** continuations costs Θ(n log n) preprocessing.
For even n, spending n/2 comparisons on disjoint pairs buys a worst-case
budget of n/2−1 later internal comparisons, and this trade-off is exact.

The theorem concerns a hard per-continuation cap. Fixing the random
coins and using uniform input orders gives the same preprocessing lower
bounds in expectation for zero-error procedures subject to that cap.
An expected cap alone would need a separate argument.

## What transfers to arbitrary matroids?

A sufficient condition is more useful here than reconstructing a total
order. Suppose a query reduces to choosing a maximum basis of a known
minor on a subset of the retained labels. Let its rank be r and ground
size m. During greedy, remove all labels spanned by the already chosen
ones for free. Among the remaining labels find a maximum by comparing
only the currently maximal elements of the known order. There are at
most w such candidates at any step. Reverse the order and dualise when
the corank is smaller. This gives at most

$$
                     (w-1)\min(r,m-r)
$$

additional internal comparisons. Use the induced partial order, retaining
even comparisons inferred via removed elements. Newly learned comparisons
can only decrease the width. The bound extends to a sequence of minor
queries by adding the costs, even if the queries are adaptive.

This estimate can be very loose. A large antichain of loops costs
nothing. The star lower bound relies on the ability of the outside to
request the maximum of an arbitrary subset. More generally, any actual
continuation that isolates an antichain in the same way gives a lower
bound, but a matroid may permit only a tiny fraction of these tests.
And reducing a meld to known minor queries may itself take comparisons.

The [continuation theorem](CONTINUATIONS.md) identifies the family of
minor queries and gives a graphic example involving connected-set maxima.

**Open direction.** For a family of subset-maximum
queries, the largest number of undominated candidates in an allowed
query is a sufficient parameter. Can it stay small when global width is
large? In a recursive algorithm the relevant budget is the sum of
preprocessing and all later comparisons, including cross-cut comparisons.
The same label should not be charged a constant at every ancestor on
a long path.

The [Lean proof for the no-revisit case](../../LinearMatroid/StarSummary.lean)
covers the two-index reduction. The width theorem and preprocessing
trade-off above have not been formalised in Lean.
