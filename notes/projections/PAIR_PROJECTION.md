# A sharp bound on the union of projected answers

[Sorting both projection unions](SMALL_STABLE.md) finds every stable batch of at most t pivots in deterministic O(n + w log(w+1)) comparisons for actual combined union size w.

Let P be the maximum size of a [paired minor](../structure/RECIPROCAL_WIDTH.md)
of M, measured in pairs. Fix any basis B and any ordered restriction of
the outsiders. For every J ⊆ B of size at most t, optimise these outsiders
after contracting B − J. The union of **all** the answers has size

    w ≤ t P.

This holds simultaneously for all orders, restrictions and bases, and
also in the dual. For t = 1 the maximum over bases and orders equals P.
For any t ≥ 1 a direct sum of P copies of U(t,2t) attains tP. Each
summand permits just one counted pair in a [block order](../pivots/PAIR_ENVELOPE.md),
at its last rank jump. No pair across summands can qualify. In each
summand leave all t rows uncontracted to get all t outsiders.

## Reverse scan

Write x₁,…,x_w for the union in increasing order. For each xᵢ there
is a witness Jᵢ of size at most t such that xᵢ raises rank over

    (B − Jᵢ) ∪ {x₁,…,xᵢ₋₁}.

This is the [projection chain](PROJECTION_WIDTH.md) property, since
removing earlier outsiders outside the union preserves the rank jump.

We build a block order backwards on B and the union. Initially all
rows Y = B are available. When processing xᵢ put X = {x₁,…,xᵢ₋₁}.
The unplaced labels are Y ∪ X ∪ {xᵢ}. Track the potential

    rank(unplaced labels) − |Y|.

It is nonnegative by independence and initially zero since B spans.

* If xᵢ raises rank over Y ∪ X, place it as the last unplaced singleton.
  Potential drops by one.
* Otherwise remove rows of Y ∩ Jᵢ one at a time until xᵢ first raises
  rank over the remaining rows and X. The witness ensures this happens.
  Let b be the last removed row, k the number removed, and Z the rows
  left. Over Z ∪ X the pair xᵢ,b qualifies. Indeed xᵢ raises rank but
  is spanned after adding b, so b must also raise rank and together
  they raise it by just one. End the unplaced order with this pair
  followed by the other k−1 removed rows as singletons. The unplaced
  rank falls by at least one while the row count falls by k. Potential
  increases by at most t−1.

Place leftover rows at the beginning as singletons and unused outsiders
at the end. With m paired steps we have w−m ≤ (t−1)m and m ≤ P.
For equality at t = 1 take a block order achieving P and its greedy
basis. In each counted pair let b be the first member and x the second.
Project onto b alone. The earlier outsiders are spanned by earlier
winners and x can replace b, so x wins this projection.

## Consequence for comparison cost

For [batch prefix repair](BATCH_REPAIR.md) put W = min(n,tP). Its
expected cost for a t-unit improvement at every threshold is at most

    O(n + W log(W+1) (1 + log(n/W)))

for W positive. Use monotonicity of u(1+ln(n/u)) on (0,n].
If P = 0 there is a unique basis. This gives an exact expected linear
algorithm whenever the maximum prefix deficit k of the initial basis
satisfies kP = O(n/(log n log log n)) for large n. One can use the
largest t allowed by that bound with a fixed constant, since P can
be computed without comparisons. Test optimality afterwards and
fall back to sorting when the promise fails. Alternatively double t
after a failed test, starting at least at one and at the stated scale
when larger. For any fixed implicit promise constant this needs only
a constant number of batches. Neither k nor the order is given.
The regime allows both P and k to grow. It does not cover arbitrary
orders on unrestricted matroids.

[PairProjection.lean](../../LinearMatroid/PairProjection.lean) proves the
rank test for the last removed row and the potential accounting for
a sequence of charged steps. The reverse construction and application
to batch repair are written proofs. [scripts/check_projection_width.py](../../scripts/check_projection_width.py)
also checks the bound on 24,576 ordered binary restrictions.
