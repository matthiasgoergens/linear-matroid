# Which greedy histories can a refinement tree produce?

[One change per key](SWITCH_TIMES.md) still allows a double-logarithmic cost for reporting, while soft reports are equivalent to the original optimisation question.

Fix a strict order π and an ordered binary tree partitioning n labels.
At a node take the slice contracting all labels to its left and deleting
all labels to its right. Record its greedy winners in order π. Splitting
a node replaces its answer by the union of its children's answers.
Equivalently, scan the current frontier left to right, using π inside
each part. This is the experiment behind the [layer charge](SLACK_CODE.md#replacing-many-cut-slacks-by-one-disagreement-per-layer).

Two conclusions limit arguments based only on these changes.

* For one fixed π and tree, **binary matroids realise every history
  possible in any matroid**. A local matching test characterises them.
* On a complete balanced tree of depth L ≥ 1 with singleton leaves,
  the sharp maximum total number of changed membership bits is
  **n(L+1)/2**. One explicit binary construction also forces a large
  weighted charge for every tree that respects its pairs.

This is a limitation of an accounting argument. The construction
says nothing about the difficulty of finding just the root basis.

## The matching test

At each node write A,B for the left and right winners after splitting
and C for the parent winners before splitting. Require

    C on the left ⊆ A,          B ⊆ C on the right.

Match the newly admitted left labels A − C bijectively to the
displaced right labels C − B on the right. Each displaced label
must precede its partner in π. These conditions, independently at
every node, are necessary and sufficient.

Necessity follows by predecessor inclusion and the
[inversion matching](../exchanges/INVERSION_MATCH.md) between π and
the stable left-first order on this slice.

For sufficiency start at the leaves, representing winners by unit
columns and losers by zeros. Inductively take the direct sum of
the two child representations. For every matched right label y
with partner x in A, add the column of x to the column of y.
Use any field. Restriction to the left is unchanged, and contracting
the left kills every added vector. All proper descendants therefore
retain the required slice.

In the π scan use A and B as coordinate bases for the two spaces.
Each modified y was a right loser, so its old part is a combination
of earlier B columns. At y we thus acquire the coordinate x ahead
of time. More explicitly, after any prefix the span is exactly the
coordinate span of the A and B labels seen so far and the partners
of modified right labels seen so far. The assertion follows by
induction since every old loser uses only earlier winners in its
own child. The partners are distinct and each arrives after its
matched right label. Thus precisely the intended right labels gain
and the intended left labels lose.

The representation can depend on π. This does not turn an unknown
order on a given matroid into a known binary instance.

## Exact maximum on a balanced tree

Write left as 1, right as 0. At a split each bit either stays put
or changes to its direction bit. Along a label's path it can change
at most once per run of equal directions. Over the n = 2^L binary
words of length L there are n first runs and n/2 new runs at each
later position. The sum is n(L+1)/2.

For equality use reverse leaf order as π. At each internal node
prescribe its right half as winners. At a singleton prescribe a win
exactly for a left child. The two tests above hold, since half of
each internal node wins both before and after splitting, and right
labels precede left labels. Every label flips at the final step.
At earlier steps it flips exactly where consecutive directions
differ. Hence the bound is sharp, even with two complementary bases
(the root and final answers are complementary for L=1 only, but
the explicit representation below supplies two bases for all L).

In particular the triangle inequality gives Σ_j |Y_j △ G| at least
half the total changes, with Y₀ = G. Even charging actual adjacent
changes instead can still cost order nL.

## One matrix for every cut between pairs

Use N pairs, indexed from zero. The two columns at i are

    e_i,     v_i = e_i + Σ e_(i-d),

where d ranges over positive integers of the form 2^j−1 with d ≤ i.
Both sets are bases by triangularity. Use decreasing pair order for
π. Within each pair either order works for the cut counts below.
Contracting a prefix of pairs discards exactly its coordinate rows.
Each interval of pairs therefore has the same construction starting
again at zero.

In any 2k consecutive pairs the last k pairs span the entire slice.
After using their unit columns and reversing the first k row indices,
the remaining square has entry one at (i,j) precisely when i+j+2 is
a power of two, with 0 ≤ i,j < k. It has a unique perfect matching.
Indeed for k > 0 let p be the largest power of two ≤ k. Every row
i ≥ p−1 must match j = 2p−2−i, since no other power is in range.
The same holds for columns. Together these force the reversal on
indices from 2p−1−k through k−1, leaving a smaller square of the
same form. Start with the empty matching. The determinant is ±1.

Thus on m pairs greedy takes both columns of the last floor(m/2)
pairs, and one middle column when m is odd. In the odd case the
last floor(m/2) pairs are independent already after contracting
the first pair, and the last ceil(m/2) span by extending the interval
one pair at the front and then contracting that pair.

At any split into a and b pairs the first a contributed
max(0,a−b) winners before the split and a afterwards. Exactly
2 min(a,b) bits change. With N a power of two, splitting pairs
in halves and finally splitting each pair with v first in π and
e first in leaf order attains the sharp bound above.

A more unbalanced tree may save many changes. But let m=a+b and
charge z log₂(2m/z) for z changed bits at a cut between pairs.
This charge is within absolute factors of

    m log₂ m − a log₂ a − b log₂ b.

Indeed z = 2 min(a,b) and the smaller side's entropy contribution
dominates up to a constant. Telescoping gives Θ(N log N) for
**every** binary tree down to individual pairs. Even stopping at
blocks of at most q pairs costs Ω(N log(N/q)) by the same argument.
This rules out choosing an unbalanced tree alone to save a charge
that includes the usual cost of locating sparse changes. It does
not lower-bound the actual entropy of the changes, which can be zero.

## Checks

[Lean](../../LinearMatroid/RefinementHistory.lean) proves existence
and uniqueness of the matching in the crossing square, the run bound
from the one-step rule, and the split arithmetic. The representation
and determinant arguments are written proofs.
[Elimination tests](../../scripts/check_refinement_history.py)
check all intervals and cuts on 96 pairs, the sharp balanced bound
through depth nine, and randomly generated matched histories on
1,000 trees. The interval test uses e first and checks the extra
middle rule for 2h+1 pairs. After taking the last h pairs, testing
the middle unit column leaves the h-square with i+j+3 a power of
two. It is singular for odd h by opposite parity. For even h both
off-diagonal parity blocks are the earlier invertible h/2-square.
