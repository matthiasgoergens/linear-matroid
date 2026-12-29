# Every changed winner has a changed neighbour

[Essential comparisons](CELL_STARS.md) verify a proposed
answer in expected O(m) comparisons for an m-key exchange cover.
For early and late orders the verifier uses only cover keys.

Fix a matroid and a partial order R of comparisons. We minimise,
breaking ties publicly. A [possible exchange](SWAP_COMPONENTS.md)
is a pair available together after some R-ideal, where either alone
raises rank but together they raise it by just one.

**Theorem.** Let p and q be two legal orders with greedy bases G
and H. For **each** x in G−H there is a y in H−G such that

* x precedes y in p and y precedes x in q, and
* x and y are a possible exchange, even if we retain every comparison
  on which p and q agree.

The witnesses need not be distinct. The [exchange grid](EXCHANGE_GRID.md)
can have d changed winners and a maximum matching of order only √d
between the two disagreement sets. The [dot matching](EXCHANGE_COVER.md)
gives distinct neighbours if we allow common winners. Here we give
up distinctness and insist on an actual change at both ends.

## Decoding the answer

For any fixed set W of labels and any fixed set F of pairs, consider
a decoder given the optimal membership bits on W and the comparison
answers on F. It must work on every extension of R.

**Exact criterion.** The decoder exists if and only if every possible
exchange either touches W or belongs to F.

Indeed two different answers give a reversed comparison with both
memberships changed by the theorem. Conversely an uncovered exchange
gives two legal orders differing only by an adjacent swap of its
endpoints. Only their membership bits change. Enumeration suffices
for decoding in the comparison model. This also gives the local
criterion for a single target x by testing just its incident edges,
with x itself counted if supplied.

Several consequences are useful even when no membership oracle exists.

* The smallest fixed set of membership bits determining the basis
  has size **exactly the vertex cover number**. In particular a cover
  of size m permits at most 2^m different bases. This is sharp for
  m disjoint rank-one pairs with no comparisons. The bound counts
  answers, independently of the cost of learning the bits.
* For a label x its bit is an antitone function of its neighbours'
  bits on the realisable patterns. If x changes from winning to losing,
  some neighbour must change from losing to winning. Thus if the
  set of winning neighbours only grows, x cannot become a new winner.
  Every neighbour is necessary when x itself is unavailable.
* If all remaining candidates agree on W, uncertainty is confined
  to nonisolated vertices of the graph induced off W. In particular
  the conclusion applies after logically inferring bits, without
  requiring that those bits were learned by comparisons incident to W.
* In [two extreme orders](FREE_SHORE.md), a single cover encodes
  each answer in m bits. For a fixed order on W the outside winners
  can only shrink as one goes from early to late. Across all W orders
  the pair of extreme bases has a description of at most 2m bits.
  The owners and intermediate maxima used in some algorithms can
  require far more information.

Membership bits here are additional data. In the original comparison
model an algorithm must still pay for the comparisons used to obtain
them. In particular the counting argument alone does not bound the
height of a decision tree.

## Proof by bypassing a common winner

Number positions from zero. Fix x in G−H. Write Pᵢ and Qⱼ for the
first i members of p and first j members of q. Use the order R of
all common comparisons. Proving the result for this R suffices.

Keep an ideal S and indices i,j satisfying

    P_posₚ(x) ⊆ S ⊆ Pᵢ,       posₚ(x) < i,       j ≤ pos_q(x),
    Pᵢ ∩ Qⱼ ⊆ S,
    x raises rank over S but is spanned over S ∪ Qⱼ.

Initially take S to be the strict p-prefix of x, i just after x
and j just before x in q. The rank conditions follow from the two
decisions on x.

Scan Qⱼ from left to right on top of S. Stop at the first y whose
addition makes x spanned. Put a = posₚ(y), b = pos_q(y). Then b < j
and a ≥ i, since y is outside S and the entire intersection is
already present. Just before the drop, at A = S ∪ Q_b, both x and y
are available. The rank drop gives a possible exchange. Moreover y
raises rank over A, so also over its strict q-prefix. Thus y belongs
to H. If y is outside G we are done.

Otherwise y wins in both orders. We want to pass y without killing
x. Keep just the following part of the scan before inserting y.

    B = S ∪ (Pₐ ∩ Q_b).

This ideal contains all common predecessors of y. The label x still
raises rank over B since B ⊆ A. Also B+x is contained in Pₐ.
As y wins in p it raises rank even over B+x. Thus x and y together
raise rank by two over B, and x remains live after y.

Restart with S' = B+y, i' = a+1 and j' = b. The required intersection
is inside B. The stopping condition holds because S' ∪ Q_b equals
A+y. We have strictly shortened the q scan. Therefore we eventually
stop at a changed neighbour. This argument uses only unit rank
increments and diminishing returns.

## Lean

[DirectExchange.lean](../../LinearMatroid/DirectExchange.lean)
proves the search invariant, termination by strong induction, the
direct theorem, local antitonicity and decoding from a cover.
[MixedDecoder.lean](../../LinearMatroid/MixedDecoder.lean) proves
both directions of the mixed criterion using the legal adjacent
swap construction. The counting consequences above are elementary
deductions from the decoder.
