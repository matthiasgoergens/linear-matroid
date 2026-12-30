# What adaptive full anchor queries buy

Choose a label and learn which labels are cheaper than it. Count
this as **one anchor**, even though it may cost n−1 comparisons.
Repeat adaptively. Predict all membership bits of a minimum basis
in a strict order, minimising worst-case Hamming error. Arbitrary
masks are allowed. We count anchors to isolate the power of choosing
pivots. This is a restricted model.

## Exact reduction for deterministic strategies

Replace the order by a hidden arbitrary basis. Replace a full anchor
query by asking whether one named label belongs to that basis.
**The optimal deterministic error after k queries is identical.**
This holds both for adaptive and for fixed query sets.

One direction is immediate. A full query determines the membership
bit by testing whether the label raises rank over its cheaper set.
In the reverse simulation, maintain a middle group of all unseen
labels. When the algorithm requests a new anchor ask its membership.
Put each winner at the cheap end of the middle group and each loser
at the dear end. This determines every comparison requested. The
final order has the queried winners in query order, the unseen
winners, the unseen losers and the queried losers in reverse query
order. It puts the entire hidden basis first, hence produces that
basis. Repeated requests use the same replies.

At a leaf, contract the known winners and delete the known losers.
Every basis of the resulting minor is possible. The optimal error
on that minor N is

    d(N) = max over bases A,B of |A − B|.

Indeed the two bases give a lower bound by the triangle inequality.
For the upper bound predict the complement of a minimiser of twice
rank minus size, using [the one-level forecast](../exchanges/FLAG_RADIUS.md)
and the [two-base union formula](../pivots/IDEAL_CORE.md#ordered-splits-and-buckets).
Thus an exact recursion starts at d for zero queries and otherwise
minimises, over elements, the worse continuation after deletion or
contraction. Omit impossible replies. With fixed queries use the
maximum distance between two bases agreeing on all queried elements.

Every query can lower the worst residual d by at most one. If two
farthest bases disagree at the queried label, exchange it out of the
basis containing it for a label of the other. This leaves a pair at
distance d−1 agreeing there. Consequently the lower bound r−k on
two complementary bases survives deterministic adaptive selection,
even with full information at each pivot.

## A linear advantage for adaptive prediction

Use the graphic matroid of the following six edges in order a to f.

    01, 12, 23, 01, 02, 13

Both triples are spanning trees. Ask b. If it wins ask c, otherwise
ask a. The four possible residual families of trees are

    00   cde cdf cef def
    01   ace acf aef
    10   abf bdf bef
    11   abc bcd bce

Each has distance one. For fixed queries the optimal error is two.
The [enumeration](../../scripts/check_adaptive_anchors.py) checks all
13 trees and gives the full table.

| anchors | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| fixed | 3 | 2 | 2 | 1 | 1 | 0 | 0 |
| adaptive | 3 | 2 | 1 | 1 | 1 | 0 | 0 |

With 2t anchors on t disjoint copies the adaptive optimum is t by
the strategy and r−k. Fixed queries cost exactly ceil(3t/2) errors.
Distances add across components and every local entry at j queries
is at least (5−j)/2. Split copies evenly between one and three
queries, using two on the leftover copy if necessary.

## Exact recovery and randomisation

For exact deterministic recovery the optimal count is n minus the
number of matroid components, including singleton components. Skip
one membership bit in each component and infer it from rank.
Conversely in a connected component of size at least two an adversary
can keep the remaining component connected. If deletion of e
disconnects it, contraction stays connected. To see this, e cannot
be spanned by a proper union of deletion components, since adjoining
it to that union would preserve the rank sum with its complement.
So contracting e preserves every individual component restriction,
and a circuit containing e meets all components and becomes a circuit
after removing e in the contraction. This joins them all. Thus one
query reduces the adversary's remaining count by at most one.

The simulation chooses the order in response to the query sequence.
It cannot justify a lower bound when the sequence depends on private
coins. On the uniform matroid of rank n/2 the deterministic exact
cost is n−1. Random pivots in the single undecided interval cost
expected O(log n) anchors and O(n) ordinary comparisons on every
order. At least half the pivots leave a child of size at most 3n/4.

There is a different obstruction that survives private coins, even
if one may choose pivots **by rank** as well. Given an
[ordered paired minor](../pivots/PAIR_ENVELOPE.md) of p pairs, use its
witness order and independently flip each consecutive pair. Even
revealing all pair identities and positions in advance, each query
touches at most one pair. All untouched orientations remain independent
fair bits after conditioning on the transcript, so each untouched
pair contributes one expected membership error. On some fixed order
the expected error plus expected anchor count is at least p. In
particular the staircase needs r anchors for exact recovery in this
model, even though ordinary comparisons within the pairs are cheap.

[AnchorGame.lean](../../LinearMatroid/AnchorGame.lean) checks the
timestamp simulation and the direct-sum lower-bound arithmetic. The
reduction, matroid arguments and randomised statements are written proofs.
