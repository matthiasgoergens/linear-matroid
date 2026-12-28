# Conditional decisions without sorting the anchors

Fix a matroid M and a strict partial order P of comparisons.
Let U have m ≥ 1 labels. Use only comparisons inside U. For the
actual order on U, determine which of its labels win in every full
completion and which lose in every completion. Structural work is free.

We can replace [sorted set maxima](../boundaries/ORDERED_MAXIMA.md) by two
**unordered submodular greedy computations**. There is an exact test
for the minimum rank of a single helper that suffices for both.
For rank ρ the [repeated-key rate](PACKET_RATE.md) gives an expected

    O(m H log₂²(2H + ρ/m)),     H = 1 + log* m

comparisons on every order. We need no bound on the induced matching,
the number of exterior labels, or how many times they occur in packets.
The rank can still be large. We give matching upper and lower rank
calculations for the [sorting obstruction](VIRTUAL_SORTING.md).

## Put the exterior as late as possible

Give each key x in U a packet consisting of its exterior predecessors
in P in a fixed topological order, then x. Occurrences of the same
original label are parallel copies (all loops for an original loop).
Process whole packets in U order. The grouped rank is

    f(S) = r_M(S ∪ {y outside U : y precedes some x in S}).

This is monotone, integer and submodular by the union construction.
At x the set seen before its own occurrence is exactly the set of
labels before x in the late completion. Each exterior label first
occurs just before its earliest required U successor. Those without
successors in U can be put at the end. This respects every precedence
by transitivity. Equivalently use the full downset as the packet,
since all other U predecessors have already occurred on a legal order.

Consequently each designated x bit is the largest possible given
the U order. For the smallest bit repeat on the dual with P and
the key order reversed, then complement the inside bits. Both
extremes are attained as whole sets by [the two virtual orders](VIRTUAL_RANGE.md).
No proxy weight or order of the exterior labels is requested.
Packet counts suffice by [count decoding](../repair/COUNT_REPAIR.md).

## The minimum helper rank

More generally prescribe an output oₓ(A) at x, determined by the
set A of preceding U labels. Here use the pair of conditional bits.
The late bit has this form by the packet test. The reverse calculation
uses U minus A minus x, also known from A.

Take a normalised monotone integer submodular g on subsets of U.
Use its complete greedy increment vector in forward order as the
only input to a decoder, apart from public data. Its rank is g(U).
For every two ideals A ⊆ B of the induced order where x is available
(excluded with every predecessor included), require

    oₓ(A) ≠ oₓ(B)  implies  gₓ(A) ≥ gₓ(B) + 1,                 (1)

where gₓ(S) = g(S+x) − g(S). It suffices to check B = A+y since
available contexts interpolate by single insertions.

**Necessity.** Slide x over B minus A in a legal order. If its
increment does not drop, each adjacent swap preserves both increments
by telescoping. The identical vector cannot encode two different
outputs. **Sufficiency.** For any two orders yielding one vector v,
all prefixes are tight, meaning v(S) = g(S), and tight sets are
closed under intersection since v(S) ≤ g(S). For the two contexts
A,B before x, both their intersection and that intersection plus x
are tight. The increment there is vₓ. Apply (1) from the intersection
to each context. This is the [helper argument](../batches/COUNT_COVER.md)
with tests only for the requested bits.

Minimise g(U) under (1) and the defining inequalities. This is an
exact integer optimisation, feasible even by sorting with decreasing
cardinality increments m,m−1,…,1. A smaller explicit choice uses
the two packet ranks. For the forward one use f directly. For reverse
packet rank h use

    h'(S) = h(U−S) − h(U) + Σ_{x in S} h({x}).

It is normalised, monotone and submodular. Its forward increment
at x gives the reverse increment subtracted from h({x}). Add the
two helpers, since their marginal drops cannot cancel. Subtract
each key's last possible unrestricted marginal as a modular term
to reduce rank further. One may also solve the two original problems
separately, which avoids paying the sum of singleton ranks in h'.
To evaluate the minimum helper, represent g by symmetric copies,
solve for the greedy counts and enumerate any compatible order with
those counts. This rank minimum concerns this decoder model only.

## A local alternative for delayed solves

In each [delayed call](../boundaries/RANGE_BILL.md) compute the helper for its live
minor and the induced transcript, retaining full transitive closure
before taking traces. This computes exactly the two tests needed by
the call, with no triangular width restriction. In particular if
at each such call the helper rank is at most m (2H)^d for fixed d,
the entire additional expected bound is

    O_d(n + Σᵥ dᵥ L(4sᵥ)),      L(t) = (1+log* t) log₂²(2+2 log* t).

Here sᵥ is incoming range and dᵥ is the loss of range. Ignore zero
coefficients. The same holds with that rank budget on each separate
packet solve. Use fresh randomness conditional on entry and the
pathwise volume estimate in RANGE_BILL. This is a sufficient condition
on reached calls. We have no general preparation achieving a linear
sum. One can always choose the cheaper available bound per call.

## Rank one despite a quadratic exterior

Give each inside label xᵢ a private rank-one group with exterior
competitors cᵢⱼ for every j ≠ i. Require just xⱼ before cᵢⱼ.
The crossing graph has induced matching size m for m ≥ 2. Sorting
its distinct prerequisite maxima would sort every inside key.
The late answer takes all inside labels. The early answer takes
only the earliest, since every later label has already seen a
competitor. A rank-one uniform helper gives both, and rank zero
cannot. The reverse packet rank before compression is m(m−1).

## Exact rank in the sorting obstruction

Take n = br keys and r ordered targets as in
[VIRTUAL_SORTING](VIRTUAL_SORTING.md#quotas-as-simultaneous-order-statistics).
Target i wins early precisely when fewer than ib keys precede it.
All late bits and the ordinary keys' early bits are constant.
The minimum helper rank in the forward orientation is exactly

    Σ_{i=1}^r ib = br(r+1)/2.

For the upper bound add uniform ranks of capacity ib on the n keys
plus target i, one summand per target. Only its own summand contributes
to a target increment. For the lower bound put ordinary keys first
in an arbitrary order. At position j fix that key x and keep its
j−1 predecessors. For each i with ib ≥ j, build a context with
ib−1 other keys and exactly the first i−1 targets, then add target i.
Use the same order of other keys throughout so all these steps lie
on one increasing chain of contexts for x. Interchanging x and
target i changes the target bit. Thus the helper increment at x
must drop by at least one on each such step, by (1) or the two
adjacent orders. Its initial contribution at j is therefore at
least the number of i with ib ≥ j. Sum over j and use monotonicity
for the remaining target steps. This proves the lower bound even
if we ask only for the early target vector.

## Checks

[Lean](../../LinearMatroid/VirtualPackets.lean) relates the late virtual
order to packet prefixes, proves stability of the designated bit
on a flat packet increment, the helper decoding implication and
the drop-chain calculation. The algorithm, probabilistic bounds and
examples are written proofs. [Tests](../../scripts/check_virtual_packets.py)
compare both endpoints with all legal completions on 600 small
binary examples and check that identical packet count vectors
always give identical designated bits.

For partial outputs see [how much helper rank one bit costs](../boundaries/ONE_BIT_RANK.md).
