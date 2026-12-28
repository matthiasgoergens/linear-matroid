# Dual melds, Higgs lifts and the limits of truncation

A destructive meld is self-dual. It joins the same two branches in
the same order. Reverse the key order and exchange the successful
minimum and maximum counts at every batch. This exchanges rejected
and accepted labels and leaves the live labels unchanged. Indeed,
the removed initial and final segments are disjoint. At a meld the
two live sets are simply united. Clipping oversubscribed requests
before the swap matters.

The structural question is what an **open** heap represents. A
single matroid records only one target size. The right information
to carry is a pair of matroids, and meld takes direct sums in both
coordinates.

## Exact construction

Let a quota subtree on E have attainable sizes [l,u]. Denote the
matroid of its feasible k-sets by M_k. The basis exchange proof is
in [TwoExchange](../../LinearMatroid/TwoExchange.lean). Write Q = M_l and
L = M_u. Then Q is a quotient of L, and for every subset X of E,

$$
 r_{M_k}(X)=\min\{r_Q(X)+k-l,\ r_L(X)\}.
$$

This is the **Higgs lift** of Q towards L by k−l. The union of all
the layers is a full Higgs lift delta-matroid. For terminology, the
rank formula, and duality see Bonin, Chun and Noble,
[§2.2 and §3](https://arxiv.org/pdf/1807.01375#page=4).
Only the pairs generated below are claimed here.

**Proof.** Give every member of X priority over its complement.
Run the two-ended heap. Let a count the accepted elements in X
and b count the live elements in X. For every target k, the
accepted elements and the heaviest k−l live elements maximise
intersection with X by the [quota argument](TWO_SIDED.md).
Consequently the rank is a + min(b,k−l). Evaluating at l and u
gives the formula.

To check the quotient condition, grow X. The number b can only
increase. Melds add the counts, and at a batch with p minima, q
maxima and N items before pops, the number x of high-priority
items becomes min(max(x−q,0),N−p−q) for successful counts.
This is monotone. Thus the rank difference between the upper and
lower matroids is nondecreasing under inclusion. Equivalently every
element in the L-closure of X is in its Q-closure, so every flat
of Q is a flat of L. The same reasoning applies to any two layers.

This gives a description entirely in matroid operations.

1. Start each element with the pair (loop, coloop).
2. Meld disjoint pairs by
   $(Q_1,L_1),(Q_2,L_2)\mapsto(Q_1\oplus Q_2,L_1\oplus L_2)$.
   To attain the minimum total size both children must attain their
   minima. The same holds for the maxima.
3. Retain any nonempty subinterval [a,b] of [l,u] by replacing
   the pair with $(H^{a-l}_{Q,L},H^{b-l}_{Q,L})$. Here H uses
   the rank formula above. A maximum pop raises the lower endpoint
   by one and a minimum pop lowers the upper endpoint by one.
4. Finish on a singleton interval for an ordinary matroid.

These rules are exact in both directions. Every quota tree is built
by the displayed rules, and every application of rule 3 is realised
by a quota on the current ground set. One may prove the converse
inductively by retaining the child trees and adding that quota.
The rank difference u−l is the live heap size.

**Duality.** Complementing every feasible set reverses sizes and
sends the pair to $(L^*,Q^*)$. In particular the lift index i becomes
$u-l-i$. Since duality distributes over direct sums, dualising a
meld gives the meld of the two dual pairs. At intermediate sizes
the bases of the parent range over **all** feasible splits of the
target between the children. For example two fresh labels melded
and then restricted to size one give $U_{1,2}$. Choosing a single
split in advance would force one particular label.

## Why ordinary truncation fails in both directions

Let C be the fixed-size interval-quota class and G the closure of
laminar matroids under duality, direct sums and ordinary truncation.
Ordinary rank-k truncation keeps all independent k-sets as bases.
Both classes are minor-closed. For C, fix a winner or loser and
adjust all containing bounds, handling loops and coloops by their
forced status. For G, push a minor through a construction. Duality
interchanges deletion and contraction, direct sums act componentwise,
and deletion commutes with truncation if one caps the target at the
remaining rank. Contracting a nonloop of a positive-rank truncation
contracts it in the input and lowers the target by one. Loops and
rank zero reduce to deletion.

### Six elements in G outside C

On 0 through 4 take the rank-two matroid with parallel classes
{0}, {1,2}, {3,4}. It is laminar. Dualise, add a coloop 5 by direct
sum, and truncate to rank three. The only forbidden triples are
012 and 034. Indeed the triples without 5 must be bases of the dual.
Every pair of old elements extends to a dual basis, so all triples
containing 5 work.

Fix a forbidden triple T. Every single exchange from T is allowed.
A rule excluding T by an upper bound must contain every insider
and no outsider, since each exchange has to decrease its count.
Thus its support is T. A lower bound similarly forces the complement.
The two forbidden triples induce crossing splits. Their intersection,
both differences and the outside contain 0, 1, 3 and 5 respectively.
No choice of sides can be laminar.

This also corrects the earlier proposed rank-five truncation of the
sum of a rank-two three-pair matroid M and its dual. Contract one
element on the M side and keep just one nonparallel element on that
side. This gives the rank-four truncation of the dual plus a coloop.
Its only forbidden four-sets are unions of two of the three old pairs.
Every three-set meets at least two pairs and extends to a dual basis.
The same crossing argument with two forbidden four-sets applies.

### Eight elements in C outside G

Use four disjoint pairs A,B,C,D. Choose four labels with at least one
from each of A,B and at most one from each of C,D. Take a basis S
with one of each. Its graph of permissible single exchanges is connected.
Within-pair swaps give four edges, and either selected member of C,D
can be replaced by either unselected member of A,B. Hence no nontrivial
direct sum is possible, since every exchange in a direct sum stays
inside a summand.

In a proper truncation every basis can be extended by one outsider
in the original matroid. That outsider can replace **every** insider.
Here preserving the lower bounds for swaps out of A and B would
require it to belong to both. Dually a dual truncation would have
an insider replaceable by every outsider. Swaps into C and D would
require that insider to belong to both.

Finally, every laminar matroid is built from singleton matroids by
direct sums and upper truncations, by processing the inclusion tree.
Push all duals in a G-expression to its leaves, allowing dual
truncation as an operation. After dropping identities the last step
must be a direct sum, a truncation or a dual truncation. The example
rules out all three. In particular it is connected and belongs to
neither the laminar nor the dual-laminar class.

## Beyond quota trees

[The follow-up note](../structure/QUOTIENTS.md) gives the comparison bound for
substituting arbitrary quotient pairs at leaves, a counterexample to
using ordinary meld across arbitrary cuts, and a research programme.

## Formal scope

* [QuotaLift](../../LinearMatroid/QuotaLift.lean) proves the rank maximum
  and attainment, interpolation, quotient inequality, endpoint sums
  and the dual meld identity. [TwoDual](../../LinearMatroid/TwoDual.lean)
  and [TwoCompileMinor](../../LinearMatroid/TwoCompileMinor.lean) handle
  reversal and complements.
* [QuotaCrossing](../../LinearMatroid/QuotaCrossing.lean) rules out every
  laminar interval presentation of the six-element triple family.
* [QuotaEight](../../LinearMatroid/QuotaEight.lean) checks connectivity
  of the exchange graph at the displayed basis and rules out both
  truncations directly on eight-label masks.

The construction of the triple family from a dual, the general
class-closure deductions and the twelve-element correction above
are mathematical arguments. The Lean statements use explicit families
and ranks, without a library of abstract matroid operations.
