# Two orders, one comparison per rank

[Pairing after sorting disjoint lists](RIVAL_ENVELOPE.md) transfers unrestricted transport bounds to perfect matchings avoiding known comparisons, including O(√k) loss on k arbitrary chains.

Fix a matroid M of rank r and two lists p,q, each a permutation of its
labels. They are advice, known before looking at weights. Break weight
ties by label throughout.

**Promise.** Whenever greedy accepts a label, it is the first label in
p or in q outside the span of the preceding winners. Rejected labels
can arrive anywhere consistent with their rejection.

**Result.** At most r comparisons, all specified in advance, recover
the minimum basis. The same construction pairs any two disjoint bases
with factor one simultaneously for all unions of two prefixes.

Taking the cheaper of the two available fronts adaptively is easy.
The surprise is that we can write down the entire comparison list
without knowing which front wins even once.

## How to pick the comparisons

Let A_i and B_j be the first i and j labels of p and q, starting with
empty prefixes. Compute R(i,j) = rank(A_i ∪ B_j). Put a dot at (i,j) if

    R(i,j−1) − R(i−1,j−1) = 1
    R(i,j)   − R(i−1,j)   = 0.

Compare p_i and q_j at every dot, skipping identical endpoints. Return
the set of cheaper endpoints. Computing the grid can take quadratic
space and rank queries. Only weight comparisons are charged.

The row marginal decreases from zero or one to zero by diminishing
returns. Hence precisely the greedy winners for p have dots, one each.
Transposing the four-corner difference shows the same for q. There
are r dots. Both endpoints raise rank over A_{i−1} ∪ B_{j−1}.
See also [inversion matching](../exchanges/INVERSION_MATCH.md).

Let F be the flat before a true winner x. Initially F is the closure of
a prefix union. If this holds and x is the first outside F in p, say
x = p_i, we can extend the p prefix inside F up to i−1. Thus

    F = cl(A_{i−1} ∪ B_j)

for some j. The row marginal is still one there, so its dot (i,v)
has v > j. The other endpoint q_v raises rank even over the larger
A_{i−1} ∪ B_{v−1}, so lies outside F. Thus x wins this comparison
(or is both endpoints), being cheapest outside F. The new flat is
cl(A_i ∪ B_j). The q case is symmetric. This accounts for every
winner, and the output has at most r elements.

**Sharp change at three lists.** Take three disjoint streams of length
r, each first in one list, and the uniform matroid of rank r. Every
interleaving obeys the promise. For every i,j ≥ 1 with i+j ≤ r+1
we can put the ith and jth labels of streams one and two at ranks
r and r+1 in either order. First use i−1 and j−1 predecessors and
r+1−i−j items of stream three. Only comparing this pair distinguishes
the two answers. Hence Ω(r²) fixed comparisons are necessary, even
though adaptive selection remains linear.

## A robust prediction

Even without the promise, count a winner as covered if its preceding
flat has the displayed description with x = p_i, or the transpose.
The argument at that single step still works. If b winners are
uncovered, symmetric difference from the answer is at most 2b.
[Mask repair](../repair/SAMPLE_POTENTIAL.md) thus gives exact expected
O(n + b L (1 + log₂ L)) comparisons without knowing b, using the
[general solver](../general/FUTURE_TREES.md) with L of order
(1 + log* n) log₂(2 + log* n).

There is a different robustness guarantee. Suppose deleting H from
all three orders leaves a true order that repeatedly takes the first
remaining item of either shortened list. Insert missing labels whenever
they block the chosen front and append leftover labels in p order.
This gives a legal full order agreeing off H. At most 2 rank(H) dots
can change outcome, since each side's endpoints are independent.
Moving H to the very end in each order
preserving its internal order costs at most rank(H) substitutions
per order, since winners outside H survive by diminishing returns.
Use a common final order on H instead if necessary, with the same
bound. In particular
the prediction error is O(rank(H)).

## One transversal relaxation for both flags

Regard each dot as a slot. Label z can occupy (i,j) if its positions in
p and q are at least i and j respectively. Both endpoint labels can
occupy it. Write Γ(S) for the slots reached by S.

* **Hall bound.** If S misses (i,j), then S ⊆ A_{i−1} ∪ B_{j−1}.
  Hence p_i raises rank over A_{i−1} ∪ S. Scanning p from S gives at
  most r − rank(S) such increases. Thus |Γ(S)| ≥ rank(S).
* **Equality on unions.** For S = A_a ∪ B_b a dot is reached exactly
  when i ≤ a or j ≤ b, by the endpoints and the position test.
  In either case p_i cannot raise rank over A_{i−1} ∪ S, by inclusion
  in S or by the zero marginal at j. Thus all increases come from
  missed dots, proving equality.

Hall now embeds every independent set into the slots. The transversal
matroid of matchable sets has the same rank on each prefix union and
is the largest such matroid under inclusion of independent sets,
since the rank table alone determines the construction. Already for
three flags this slot description can fail. In U(2,3) start each
list with a different label. Each singleton must reach one slot and
each pair two, impossible with two slots.

Match disjoint bases X,Y separately into the slots and pair occupants.
For every prefix union S at most rank(S) pairs touch S. Counting both
ends gives

    #pairs split by S ≤ 2 rank(S) − |X ∩ S| − |Y ∩ S|.

A singleton of a parallel pair shows sharpness. Arbitrary chains can
be refined to prefix lists. For overlapping bases first contract
their intersection and delete common losers. Prefix unions restrict
to prefix unions, and the right side cannot increase since adding
common winners outside S raises rank by at most their number.
There is no direct exchange or prior incomparability constraint here.
Contrast [forest rivals](FOREST_RIVALS.md). For more chains see
[cone prices](CONE_PRICES.md).

When q reverses p, the slots become jobs with windows [i,n+1−j].
The number of jobs confined to an interval I is r − rank(E − I)
by equality on its complement. Deleting D still allows all jobs to
be scheduled iff every interval has at least that many positions
outside D. Indeed the union of any collection of windows splits
into interval components, so these tests imply Hall. Equivalently
the dual relaxation imposes exactly the original dual rank quotas
on all intervals. See [interval releases](../trees/RANGE_RELEASE.md).

## Verification

[TwoFlags.lean](../../LinearMatroid/TwoFlags.lean) checks the Hall
count, tightness and the local front lemma. Hall's theorem, the global
algorithm argument and the consequences above are written proofs.
[Small tests](../../scripts/check_two_flags.py) check every subset,
prefix union and front path on sampled binary and Vámos instances.
