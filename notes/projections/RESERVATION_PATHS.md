# When can we hide a batch by changing its prices?

[Half votes](HALF_VOTES.md) give an unconditional prediction
advantage from the same projection, for any release set on two bases.

[Nominee layers](NOMINEE_LAYERS.md) remove many distinct replacements
at once. Here is a different test that permits an entire uniform
selection in one batch, even if every winner nominates the same
loser. It also gives a price interval for each hidden item.

Minimise in a finite matroid. Give the labels distinct ordered prices,
using ranks and public tie breaks if necessary. Let G be the true
greedy basis and H **any** second basis. Write D = G △ H and
B = E − D. Put an arc u → v for every feasible swap of u out and v
in at **either** basis. Write u ⇝ v for reachability, including
length zero.

## The exact test

For 0 < t < 1 reserve the following amounts on D, writing basis
indicators as vectors.

    z = ((1−t) G + t H) restricted to D.

Use the [projected rank](../prediction/CRITICAL_COPIES.md#a-fractional-test-with-no-denominator-bound)
on B, and take its greedy increments in the original exterior order.

    f(P) = min over T ⊆ D of r(P ∪ T) − z(T).

The following are equivalent.

1. The increments are exactly G on B.
2. For exterior u ⇝ v the original prices satisfy w(u) ≤ w(v).
3. Changing prices only on D can make G and H simultaneously optimal,
   allowing ties.

In particular the answer to the exactness test is independent of t.
At t = 1/2 **only D is needed to run the projection**, since every
reservation is one half. Use the [two-copy construction](HALF_ELIMINATION.md#one-solve-on-the-exterior)
and divide exterior counts by two. The projected rank formula follows
also from the [symmetric copies formula](../repair/COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
applied to the reserved copies together with both copies of P.
In minimising the copy rank cost, adding missing labels of P to the
rank term costs at most their two copies. The reserved copies are
independent since G and H witness feasibility.

**Proof.** The gap f(P) − |G ∩ P| is the minimum, over sets U with
U ∩ B = P, of

    (1−t)(r(U) − |G ∩ U|) + t(r(U) − |H ∩ U|).

Both terms are nonnegative. For a basis F its deficit vanishes
exactly when U is closed under predecessors in the exchange graph at F.
Indeed each outsider in U must be spanned by the basis members in U,
equivalently its entire fundamental support lies there. Thus zero gap
means P extends to a predecessor-closed set in the union graph.

The empty and full gaps vanish. The increments are correct precisely
when all exterior prefixes have zero gap. For each prefix take all its
ancestors. This is an extension exactly when it adds no further
exterior label. This proves the path test.

For simultaneous optimality prices must be nondecreasing on every
arc, by the basis exchange criterion. That implies the path test.
Conversely assign to each label the maximum exterior ancestor price,
using a common bottom value for an empty set. This is monotone and
fixes the exterior prices. Dually the minimum exterior descendant
price gives a simultaneous upper assignment, with a common top value.
These are the sharp coordinate bounds within the chosen global range.
Every value between them is attainable separately, by interpolating
the two assignments. Joint choices must still respect the arcs.

## Decoding shared replacements

Suppose the test passes. The algorithm only knows D. Solve the
exterior once and fix those decisions by contraction and deletion
in the original matroid. On D the local matroid L now has two
complementary bases, the restrictions of G and H. Every X ⊆ D has

    2 r_L(X) ≥ |X|.

Enumerate the equality sets by unweighted rank. Both bases saturate
every equality set. These sets form a lattice under union and
intersection by submodularity. Take any maximal chain from empty
to full. In each successive difference contract the preceding set
and restrict to the difference. Solve the resulting slices separately.
Their answers give the local optimum. Indeed the local optimum G
saturates the chain, so its pieces are feasible bases, and any choice
of slice bases combines to a basis by contraction.

The atoms here are the differences of the chain. No equality set
splits one, since intersecting with the upper boundary and adjoining
the lower would refine the chain. Hence the partition does not depend
on the maximal chain. Nor does the slice rank on an atom A. For two
possible lower boundaries P,Q, their union is tight and avoids A.
Adding A to that union is tight too. By diminishing returns the rank
increment of any X ⊆ A can only decrease from P to the union, and
the decrease is at most the decrease on A, which is zero. Likewise
for Q.

**Consequence.** If each slice is uniform, use linear selection in each.
The cost is O(|D|) comparisons beyond the exterior solve. More generally
each slice can use its own algorithm. The test, the two bases and the
prices are for analysis. Verify the final answer and fall back to a
general solver on failure, including nonintegral exterior answers or
a failed structural check. Verification adds expected O(n) comparisons.
This gives an expected linear bound, for example, with uniform slices
and |B| = O(n/(J log₂(2J))) by the
[general solver](../general/FUTURE_TREES.md), J = 1 + log* n.

In a uniform matroid every common winner is cheaper than every common
loser, the only possible distinct exterior endpoints of a path.
One can therefore hide **any** equally sized sets of winners and
losers together. On a balanced uniform matroid take D = E without
learning a single bit. This avoids the sorting obstruction for
explicit nominee schedules. Arbitrary matroids need not have uniform
slices, and we have no general method to find a useful D cheaply.

## Quantitative version for any supplied mask

For the chosen H form a bipartite graph on exterior labels with edges
u,v whenever u ⇝ v but w(u) > w(v). The sides are common winners
and common losers. Let k be the minimum vertex cover size. This is
also the minimum number of exterior prices we must free, in addition
to D, to make the two bases simultaneously optimal. Apply the price
extension proof to the remaining fixed labels.

Give the algorithm any S and reserve one copy per label there. For
i outside S let c(i) be its number of winning copies. Then

    Σ outside S |c(i) − 2 G(i)| ≤ 4k + |S − D| + 3|D − S|.

One may minimise over all H after the fact. This controls exterior
predictions only. In particular, the local decoding argument above
requires correct exterior decisions.

First use S = D. Move the covered common winners to the front of
the exterior order and the covered common losers to the end.
The path test now passes since a common winner has no incoming
nontrivial arc and a common loser no outgoing one. It follows that
this order gives the target exterior counts. Moving one occurrence
in a matroid greedy scan changes at most one winner to a loser and
vice versa. For a move earlier, every crossed item has a larger
predecessor set and can only lose, and the moved item can only gain.
Total rank is fixed. Reverse the argument for a later move. Thus
moving back at most 2k copies costs at most 4k disagreements.

Now add an extra label to the hidden mask. In the scan with first
copies of hidden labels first, exterior in the middle, and remaining
copies last, this moves the new label's first copy earlier and its
second later. On the other exterior labels the net effect costs at
most **one** disagreement if the two copies previously both won or
both lost. In the first case moving the first earlier has no effect,
and in the second case one can move the second later first with no
effect. For a previously split decision both moves together cost at
most two, but dropping the split label saves one old disagreement.

Conversely release a hidden label. On the old exterior the greedy
predecessor sets before its new position lose one copy and those
after it gain one. If a gain and a loss both occur this could cost
two. To control this case, first release all missing labels **before**
adding extras. While releasing, the remaining reservations need not
all extend with counts exactly one in an arbitrary instance. However
here each remaining hidden set is a subset of D, so G and H still
witness feasibility. The old exterior together with the returning
label has total count one higher. A returning count of zero or two
therefore forces just one change on the old exterior, since each
direction costs at most one. A returning count of one costs one
disagreement itself and at most two on the old exterior. Both cases
cost at most three.

### Small sharp examples

* In rank two take parallel classes {1,2}, {3,5}, {4}, with smaller
  labels cheaper. G = {1,3}, H = {4,5}. There is only one common
  exterior label, so k = 0. Reserve S = {1,4,5}, missing 3.
  The exterior takes one copy of 2 and none of 3. The error is three.
* On six labels take as bases all triples except 123, 245, 346, 156
  (the binary plane with a point deleted). G = 124 and H = 456.
  Exterior winner 4 reaches cheaper loser 3 via 6, so k = 1.
  Reserving D = {1,2,5,6} allows both copies of 3 by colouring
  into 135 and 236. Thus the error is four.

## Checks

[Lean](../../LinearMatroid/ReservationPaths.lean) proves the fundamental
support criterion, equivalence of zero weighted gaps on every exterior
prefix with the path condition for positive integer coefficients, and
the monotone price extension for natural prices. It also checks budget
arithmetic. The copy interpretation, decoding algorithm and perturbation
argument are written proofs.

[Exhaustive test](../../scripts/check_reservation_paths.py) uses every
labelled rank-three binary matroid on six elements with a fixed order.
It tests the equivalence at one half on 10,240 choices of matroid and
second basis, of which 402 fail the path test. It checks the error
bound on all 655,360 choices including the supplied mask.
