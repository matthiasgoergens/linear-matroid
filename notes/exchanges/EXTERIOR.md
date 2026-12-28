# Matching outside a smaller problem

[Inserting matched labels into the scan](INTERLEAVE.md) saves
linear rank over placing them at the ends. Two spanning tests give
the exact minimum charge. At zero cost only local disagreements
can lie on an obstructing cycle alongside exterior labels.

[Eight exceptions](SLOT_BARRIER.md) can defeat a cheap tree of rank
splits followed by the two-position test. Here is a different operation.
Once we have matched some labels, we no longer need to accommodate
an arbitrary greedy scan on them. We can instead place **some before
and some after** an arbitrary scan of the remaining problem. This
distinction saves linear rank in the example.

## The transfer inequality

As in [rank splitting](RANK_SPLIT.md), A and B are matroids with
complementary reference bases X and Y. Write d for the largest
symmetric difference of their greedy answers on any common order.
Keep a set U. In A contract the exterior X labels and delete the
exterior Y labels. In B do the reverse. Write dᵤ for the analogous
maximum in these two minors.

Partition the exterior arbitrarily into E (early) and L (late).
Use subscripts for intersection, for example Xₑ = X ∩ E.
Define the following charges, with Xₒ = X ∖ U and Yₒ = Y ∖ U.

    incoming A = r_A(Xₒ ∪ Yₑ) − |Xₒ|
    outgoing A = r_A(Xₑ ∪ U)  − |Xₑ| − |Xᵤ|
    incoming B = r_B(Yₒ ∪ Xₑ) − |Yₒ|
    outgoing B = r_B(Yₑ ∪ U)  − |Yₑ| − |Yᵤ|.

Directions here are relative to the exterior. Incoming counts the rank of early outsiders projected onto the
retained basis. Outgoing counts the rank of retained outsiders
projected onto late exterior basis labels. The formulas apply without
a representation. If their sum is c, then

    dᵤ ≤ d + c.

**Proof.** Take any order on U. Place E before it and L after it.
In A the parent scan on U has prefix E and the local scan has
prefix Xₒ. Greedy winners over either prefix are contained in the
winners over their intersection Xₑ and contain the winners over
their union Xₒ ∪ Yₑ. This holds element by element by diminishing
returns with the earlier U labels included.

The larger winner set has size r_A(Xₑ ∪ U) − |Xₑ|. The smaller
has size |X| − r_A(Xₒ ∪ Yₑ) since U and Xₒ contain a basis.
Their difference is precisely the sum of the two A charges.
Repeat in B. On the same parent order there are at most d
disagreements even including the exterior. The triangle inequality
gives the result. The prefix comparison and transfer are checked in
[Lean](../../LinearMatroid/Exterior.lean).

Putting everything early or everything late recovers the corresponding
one-child cut price. The new option is to minimise separately on the
exterior X and Y labels. For example, a subset of exterior X placed
early contributes only to incoming B and its complement only to
outgoing A. Thus either orientation of an ordinary cut can be
arbitrarily more expensive than this transfer.

## A zero cost test

Orient full fundamental edges from each basis to its outsiders.
There is a choice with c = 0 exactly when **no exterior vertex has
both an incoming and an outgoing edge to U**.

Indeed, an exterior X label placed early costs zero in B precisely
when it has no B neighbour in U. Placed late it costs zero in A
precisely when it has no A neighbour in U. These tests hold jointly
since a set lies in a flat if every member does. Exchange A and B
for the other shore. Put exterior vertices with an outgoing edge
to U early and those with an incoming edge from U late. Unconstrained
vertices may go on either side. If t exterior labels fail the test,
the same rule breaking ties arbitrarily costs at most t, since each
such label accounts for at most one rank increment or missing basis
coordinate.

This test refers only to edges touching U. Cycles running through
several exterior vertices are harmless.

## Application to robust matching

First match the exterior using any target pairs already certified.
If s exterior labels go unmatched, those are lost. The remaining
problem uses the two minors above. Every target pair witnessed by
paths in these minors remains valid in the parent because their
fundamental graphs are induced and the original orders restrict.
The two local reference bases are still optimal under their respective
orders by the same support inequalities. In particular, a residual
theorem leaving at most C dᵤ labels unmatched gives total loss at most

    s + C(d+c)

counting labels on both shores. Transfers can be iterated, adding the
charges along the sequence. They can also be interspersed with ordinary
splits, which add twice their price to the sum of disagreement budgets.

In the [eight-exception family](SLOT_BARRIER.md), keep the two old
copies and match all the added groups diagonally. Only z₈ and w₆…w₈
can send edges into the old labels. Only w₁ and z₁…z₃ can receive
edges from them. Thus the added groups disappear at zero cost.
In contrast, making the old labels one child of an ordinary rank
split costs at least m in either direction by the dense attachments.

Even the old copies can now be split cheaply. Separate the copies
for free. In the unprimed copy separate the four corresponding
group pairs (a,α), (b,β), (c,v), (d,u) in **reverse** index order,
taking the last remaining pair first each time. For F and F⁻¹ both
matrices are block lower triangular, so the first child's rows
against the other child's columns vanish. Replacing F⁻¹ by G
costs at most two at each split, also for the mirror. Inside each
pair the diagonal matrices are inverses, giving identical minors.
This yields a bounded total price for the combined method. The
example also has the simpler direct diagonal solution.

A natural question is whether large groups of target pairs can
always be removed at small total charge until the residual instance
admits a direct matching theorem. The transfer inequality alone
does not supply those pairs or an optimisation algorithm.
