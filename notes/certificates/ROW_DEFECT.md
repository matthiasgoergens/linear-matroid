# When can several row minima be wrong together?

[Charging mistakes to cheaper blockers](BLOCKER_HALL.md) weakens
the suspension test and gives an exact matching interpretation.

Take any matroid M and any family of subsets called rows. Nominate
the cheapest label of every nonempty row. Count distinct nominees
outside the minimum basis. **Their worst possible number has an
exact description by a sequence of rank tests.** Each row can be
wrong in isolation while only two mistakes are possible together.

The resulting [load criterion](#a-load-test-without-a-common-basis)
lets each target have its own row, without specifying any substitute
matroid. A single error budget covers the entire family. It also
works for unrepresentable matroids. We charge only weight comparisons.

## A backwards construction

Let P be the transitive strict order already learned, cheap first.
Use fixed tie breaks. Start with U empty. Repeat the following
move, choosing a row R and label x.

1. Require x in R outside U, with no P-predecessor of x in R.
2. Let V be the upward closure of U ∪ R, including U ∪ R itself.
   Require x to be spanned in M by E − V.
3. Replace U by V.

The maximum number of moves is exactly the maximum number of
distinct mistaken nominees over linear extensions of P. Call it
q(P). This is a finite unweighted search. For empty P, V is just
the union. In particular q(empty) vanishes precisely when every
row is the complement of a flat.

**From an order to moves.** Process the mistaken nominees from
dearest to cheapest, using one witnessing row apiece. All members
of the rows already used are strictly dearer than x, as are their
successors. Every label cheaper than x lies outside V. These cheaper
labels span x since it lost, giving the required test.

**From moves to an order.** For each step, suppose the cheaper
steps (later moves) have already ordered E − V. Append x. All
its predecessors are in E − V since U was upward closed and x
was minimal in R. The rank test makes x lose, and its row has not
been touched. Finish E − U in any compatible way. This induction
starts by ordering the complement of the final U arbitrarily
subject to P. Each prefix being extended is a down-set, so the
result at the initial U is a full linear extension.

[RowDefect.lean](../../LinearMatroid/RowDefect.lean) proves both directions
for empty P. `extract` converts the actual mistake count into a chain.
`realise` constructs a duplicate-free ordering of the full complement
of any reserved U from a chain. It may produce additional mistakes.
[OrderedRowDefect.lean](../../LinearMatroid/OrderedRowDefect.lean)
proves both directions with precedence constraints, also allowing
a specified mark per row. The applications below are written proofs.

## What suspensions cost

With H deleted, restrict M, each row and P to E − H. Write q_H
for the new test. The induced order must retain comparisons through
deleted labels. The number of nominees wrong in the original
problem is bounded by

    q_H + |H|.

Indeed at most q_H lose in the restriction. Every original winner
outside H survives restriction and the rank cannot increase.
For empty P we always have q_H ≤ q(empty). Append H at the expensive
end of any restricted order. All restricted mistakes persist.

With comparisons one must account for the deleted predecessors.
For example take a coloop a and arbitrarily many loops cᵢ.
Use the rows {a,cᵢ} with P forcing a before each cᵢ. Deleting
just a increases the defect from zero to the number of loops. Thus use
the maximum q_H over all H, or just the empty-P bound. A sharper
option is to charge the actual excess over the suspension penalty
by enumerating compatible orders.

This test includes the common quotient case of [proxy
loads](PROXY_LOAD.md). If every row is a complement of a flat in
N, all nominees win in N. A common quotient Q of N and M gives
q(empty) ≤ r(N)−r(Q). The test can be much smaller.

## Two errors versus a linear change of basis

Take 2s disjoint copies of the graphic matroid of K₄, with s ≥ 1.
Partition each copy into complementary spanning paths A and B
(for instance 12,23,34 and 13,14,24). Index the 6s labels aᵢ
in A and match each to a label bᵢ in B in the **opposite half**
of the copies, bijectively. Use the rows

    Rᵢ = {aᵢ} ∪ (B − {bᵢ}).

An aᵢ nominated by this row beats every B label in its own copy.
It wins since its true fundamental cocircuit at A lies in Rᵢ.
Only the first two B labels can be nominated. Both can lose.
Place all A labels of the first half first, then two B labels
of that half, then everything else. Rows indexed in the second
half nominate both. Thus q(empty) = 2, even though **every**
row can nominate a loser on some order.

Now insist these same rows be the fundamental cocircuits at A of
a binary proxy. Its matrix must be [I | J+I] with J all ones.
Take the A labels of the first half followed by the B labels
of that half. All those B labels lose in M. In the proxy their
projection away from the first A half has matrix J+I of size
3s, of rank at least 3s−1. Thus at least 3s−1 proxy winners are
wrong. The same submatrix lower-bounds the rank of the binary
change because the original cross block is zero.

This separates the two error measures on the **same rows**.
The example itself is easy to solve by components.

## A load test without a common basis

Fix 0 < δ ≤ 1, η > 0 and an integer d ≥ 1. Put

    β = δ/(1000 · 97^(d+1)).

Prepare the public groups and menus of [local load](LOCAL_LOAD.md)
using expected linear comparisons, and let P include the resulting
price experiment. Choose either polarity. For any set T of targets,
give each x in T a row Rₓ containing x. Rows may overlap arbitrarily.
Require the simultaneous mistake test q_H ≤ βn for every suspension
set H, using P in the chosen polarity. This condition is searchable
without learning any further weights.

Draw arcs x → y for y in Rₓ other than x unless P proves x cheaper
than y. Include backwards arcs. Consider selections of at most dn
arcs hitting each valid price offer R fewer than η c_R times.

**Criterion.** Suppose on each minor and each order with fixed
positive probability some such family and menu entry force every
selection to leave at least δn targets of outdegree below d.
Then exact optimisation takes expected linear comparisons.
The rows themselves can be chosen after the experiment and are
not part of the menu. Only the interpretation of the offers must
be public given the entry.

**Proof.** Apply the ticket argument to a bipartite graph with a
left and right copy of each label. In each price group place the
right copy immediately before the left copy of the same label and
double all gap prices. This preserves the validity of offers on
arcs and the total group size remains linear. A certified left to
right comparison between distinct labels certifies the underlying
direction. Set the error tolerance to allow at most βn/4 exceptional
copies in the price search, normalising to the original n. The
ticket proof uses at most 2dn arcs if both sides request. Keep
only the tickets requested on the left, or run it with only left
requesters from the start. Insertion at a deficient left vertex
still works, and the weighted mass bound uses at most dn tickets.
The matching step is unchanged. Hence after dropping a set Z of
at most βn original labels, at least (δ−β)n remaining targets
have fewer than d uncertified competitors outside Z.

Search for rows and Z meeting just this last conclusion and the
mistake test. Abstain if none exist. Start with H = Z. In each
of d+1 rounds take the distinct minima W of all nonempty rows
outside H by shared set minima, then suspend all of W. A counted
target, until nominated, uses up a fresh cheaper competitor in
its row every round. All counted targets are therefore suspended
by the end. With h = |H| before each round and z the maximum of
zero and all scores |W|−96h, we have

    h' ≤ 97h + z,
    (δ−β)n ≤ h_final ≤ 97^(d+1) (βn + z).

Consequently z is positive and the round attaining z gives
|W|−96|W−G| ≥ z−96βn ≥ δn/(2 · 97^(d+1)). This uses one
simultaneous error bound in the selected round, with no charge
per row. [Noisy prediction](NOISY.md#accumulating-guesses)
finishes on ordinary minors. The score guarantee is pointwise
whenever the search succeeds, even if the family found differs
from the one used by the packing proof.

This leaves the main question open. One can now look for many
short rows by ruling out long sequences of simultaneous mistakes,
even when no single low-rank change explains all those rows.
