# One unmarked group suffices in a prescribed direction

[Omitting sample coloops](CORE_THINNING.md) and changing rates gives positive credit from near-tight sets inside a random restriction, even on two bases.

Here is a simpler alternative to the [marked group](MASS_CUT.md)
reduction. It only needs ordinary half-sampling. The direction matters.

**Open local question.** Given a matroid partitioned into two supplied
bases, minimise in a strict order. Can we find a nonempty set X
and a matroid Q on X such that

* every global winner in X wins in Q for every order consistent
  with our comparisons,
* E rank(Q) ≤ (.25−ε) E |X| for some absolute ε>0,
* E comparisons ≤ C E |X| for some absolute C?

Require the bounds for each input order. There are no marked labels.
The first condition is called safety. The procedure may use internal
duality but must deliver the guarantee in the specified direction.

**This is equivalent to expected linear comparisons for arbitrary
matroids.** Necessity follows by taking the losers of an exact solve
as loops. We prove sufficiency below. We can even replace rank(Q)
by the expected rank of a random half of Q, given Q. And if we
allow any fixed positive fraction of labels to be excluded, the
procedure may choose its direction after the comparisons.

## The account for one group

Put x=|X| and let H(Q) be the mean rank of a subset sampled with
independent fair coins. This function of Q is free in the comparison
model. Give the group credit

    W(Q) = x − 4H(Q).

Sample S this way, request an exact answer on Q restricted to S,
then filter all of X by Karger's rule. Reject a label when spanned
in Q by its cheaper sampled predecessors. Every rejection loses
in Q by diminishing returns, so safety makes it a global loser.

The mean number kept is exactly 2H(Q). A label's survival ignores
its own coin, and sampled survivors form the greedy sample basis.
The [filter](FILTER_CHANGES.md) needs only the sample answer
and expected O(x) extra comparisons. This includes the cost of
classifying absent labels. We never request an exact solve of Q.

If all rejections are distinct real decisions on an n-label input,
the expected combined size of the exact sample request and the
residual problem is at most

    x/2 + n − x + 2H(Q) = n − W(Q)/2.                       (1)

### A gap even after optimising the subset

Here is a binary Q on 63 labels. Take three copies of each of the
16 coordinate vectors eᵢ, and one copy of eᵢ+eᵢ₊₁ for each of the
15 edges of a path. Every nonempty restriction has rank **strictly
above** one quarter of its size. Indeed look at the forest of
selected edges, including isolated vertices carrying selected
coordinate vectors. A component on v vertices with a coordinate
vector spans all v coordinates but has at most 4v−1 labels.
A component without one has v−1≥1 independent edges. Sum over
the disjoint supports.

Yet a coordinate vanishes from the entire sample whenever all
its incident labels are absent, with probability at least 1/32.
No independence between these events is needed. Each missing
coordinate costs a full dimension, so H≤16−16/32=15.5.
Consequently W≥1. Disjoint sums give linear credit with the same
strict obstruction on **every** nonempty subset.

One can even obtain this Q as a safe group on two supplied bases.
Put the 63 columns in a 16 by 63 binary matrix A, choose 16
pivot columns forming a basis, and append 47 rows to A so the
square matrix is invertible (use identity rows on the nonpivots).
Take this square basis and the identity basis. Put the 47 added
coordinate vectors first in price, the square basis next and the
remaining 16 coordinate vectors last. The two boundaries can be
verified in linear comparisons by extrema. The middle interval
after contracting its predecessors is exactly Q.

For the partial order consisting of just these interval boundaries,
**even changing the auxiliary matroid on any nonempty subset of
the middle interval cannot pass the raw quarter test**. Put that
subset first inside the interval. Exactly its restriction rank many
labels win there, so safety requires at least that much rank.
This last statement concerns the boundary information alone.
Comparisons used to verify the boundaries may reveal more, and
the other two intervals already contain easy decisions.

## Making all rejections real

For an arbitrary matroid M take the [density cut](../projections/PARTIAL_STEP.md#choosing-a-direction-without-comparisons).
Specifically choose A maximising |A|−2r(A). Take whichever of
M/A or (M|A)* has larger rank, using reversed prices in the latter.
Each splits into two independent sets by matroid partition. A local
winner in the first case wins globally, and in the second case loses
globally.

Extend the two sets to bases with fresh parallel copies, placing
all copies last. The real labels span, so all copies lose. **Now
dualise the padded instance and reverse its order** before invoking
the local procedure. This is still a pair of supplied bases. Every
dummy is now a winner and every loser gives a real decision.
In particular even if the returned X contains dummies, none can
be rejected by the filter. No trimming or correction is needed.
The artificial comparisons are either free or one real comparison.

The expectation of W is at least 4ε E x. Equation (1) thus pays
for the O(E x) local comparisons. There is no additive O(n) scan
of the current problem in comparisons. The density cut, construction
of Q from the transcript if needed, and minor operations are free.

## Why a tiny group works

Generate the tree of recursive requests using their mathematical
answers first. Conditional on the parent instance and order, both
children together have expected size at most the parent size minus
2ε E x. This holds even when a sample request can be larger than
the parent on an individual draw. Sum through any finite depth.
Expected total x is at most n/(2ε), hence the same bound holds
over the whole tree. Since x≥1 at every nonempty node, the tree
is finite almost surely. Evaluating it with fresh randomness in
each request therefore yields the correct answer in expected O(n)
comparisons. Requests on auxiliary matroids may be arbitrary, which
is why we recurse through the general reduction.

Equivalently we may allow failures or empty groups if for every
input E[1+x+comparisons] ≤ C' E W(Q). This pays for the number
of attempts as well.

## Choosing either direction with almost everything marked

Fix any constant η>0, however small, less than 1/2. Suppose the
algorithm works in either direction of its choice on two bases
when given a **single common** marked set of size at least (1−η)N.
Require X to lie in that set. Use the same quarter threshold,
including the random-half version.

For a general n-label instance use [shared padding](../structure/SHARED_PADDING.md#the-construction)
with T pairs of the instance and its reversed dual, each copy in
a separate price interval. Choose a fixed T with 4/(T+4) ≤ η.
Mark all 2Tn real labels, leaving only the 8n padding labels
unmarked. The actual greedy answers on each real interval are
the appropriate copies, also after a global reversal and duality.
It suffices for the local hypothesis to hold on just these
instances, including the indicated orders and marks.

Split Q along its own interval order, contracting earlier whole
pieces before restricting to the current piece. Each resulting
Qᵢ is safe in its corresponding orientation on the original
problem. For every sampled subset S,

    Σ rank_{Qᵢ}(S ∩ Xᵢ) ≤ rank_Q(S).

Indeed the increment on the right contracts only the earlier
sampled labels. Taking expectations gives Σ W(Qᵢ) ≥ W(Q).
Use **one** maximum-credit interval, allowing empty intervals.
Its credit is at least W(Q)/(2T), and every rejection there is a
distinct original decision. This avoids counting decisions in two
different copies of the same label. Equation (1) now gives expected
decrease at least (ε/T) E x. The same telescoping proof applies.

Thus one may seek a local group with 99.99% of all labels available
in either direction, or with 100% available in the specified
direction. Neither construction supplies the local procedure.

[Lean](../../LinearMatroid/PoolCredit.lean) checks the exact fair-coin
accounting by induction over the full sampling tree, the rank cap,
the real-rejection implication, the two-child debit and interval
averaging. The padding, filtering implementation and recursion
argument here are mathematical proofs.
