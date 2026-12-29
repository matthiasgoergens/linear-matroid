# Verifying a basis at the scale of an exchange cover

[A failed verification](CONE_SPLIT.md) can separate independent
subproblems in the same expected comparison budget.

Let P be a known strict comparison order. Minimise in a hidden
extension with public tie breaking. Let W of size m cover every
[possible exchange](SWAP_COMPONENTS.md), and put C = E−W.
Structural computation is free.

The [membership decoder](DIRECT_EXCHANGE.md) bounds the number of
possible answers by 2^m. Here is a complementary certificate bound.

**Theorem.** Given a proposed answer, one can check it in expected
O(m) additional comparisons on every input. This works for the
actual basis and for either [extreme order](FREE_SHORE.md).
The actual-basis verifier uses at most m comparisons touching C,
even deterministically. The extreme-order verifiers compare only
members of W. In either case a failed comparison test can return
a strictly improving single exchange for the order being tested.

The proposal may consist just of the m membership bits. Use
enumeration and the decoder to reconstruct the unique legal answer
with those bits if it exists. An unrealizable proposal is rejected
without any comparisons, with no promise of a single exchange.

## The essential comparisons form cliques around each centre

Fix a basis B realised by some P-extension. Add to P every fundamental
exchange arc b → x, where b belongs to B, x is outside B and B−b+x
is a basis. Call the transitive closure Z. The extensions giving B
are exactly the linear extensions of Z by the greedy optimality test.
Call a Hasse edge of Z **new** if it is absent from P. Every new
edge is an original fundamental exchange arc. They suffice together
with P. Each is individually indispensable if all the others are
kept, since it can be reversed by an adjacent swap. In particular
each is a possible exchange.

**Star lemma.** At a fixed label w, all neighbours along new edges
are pairwise adjacent in the possible-exchange graph.

Here is a rank proof. A P-ideal S is a Z-ideal exactly when it is
tight, meaning r(S) = |S ∩ B|. Indeed every nonbasis label in S must
be spanned by S ∩ B, equivalently its whole fundamental support must
be there. All new edges at w have the same direction, determined by
its bit in B.

* For outgoing edges w → x take S to be the complement of the weak
  Z-upset of w. Then w and all such x are P-available. Every strict
  Z-predecessor of x other than w is in S by the Hasse condition.
  The sets S, S+w and S+w+x are tight but S+x is not. Thus all x
  are parallel nonloops to w after contracting S. Every pair can
  exchange at that same ideal.
* For incoming edges x → w and y → w take the strict Z-predecessors
  of w and remove x and y to obtain S. Again w,x,y are P-available.
  The sets S, S+x, S+y and S+x+y are tight. Adding w to the first
  three raises rank, since each resulting set omits a required
  predecessor. Adding w to the fourth does not. Consequently x and
  y are parallel nonloops after contracting S+w.

In particular each w has at most one new neighbour in C. There are
at most m new edges touching C, since C is independent in the
possible-exchange graph. The centre of a star may itself be in C,
in which case it may have many neighbours in W.

## Three verification algorithms

**Actual order.** Check those at most m external comparisons directly.
For each target of internal arcs test its latest incoming source
against it. There are at most m set maxima on W and m final comparisons.
Use the [batched set maximum bound](../../THEORY.md#verification-and-sampling).
A failed inequality gives the indicated fundamental exchange.

**Early order.** Each x in C is inserted just after its last W
predecessor in P, defaulting to the front. Write U(x) for these
predecessors. All that is required is to check the new edges.

| New edge | Test on W |
| --- | --- |
| a → b internal | a precedes b |
| x → b with x in C | every member of U(x) precedes b |
| a → x with x in C | some member of U(x) follows a |

An empty U gives a vacuous universal test and an impossible existential
test. Equality with an endpoint cannot arise because the edge is new
and the proposal is feasible. Keep track of origins when merging
tests so a failure still supplies an exchange.

The first two types are ordinary precedence constraints. In addition
each key has **at most one** requirement to precede some member of
a specified set. Thus there are at most m incoming maxima for the
ordinary tests and m maxima for the existential ones. Each test can
itself be a maximum query by including the tested key in the set.
For example, a must not be the maximum of {a} ∪ U(x) in the last row.
Empty cases can be checked structurally.

**Late order.** Reverse and dualise. This uses minima on the same keys.
The cover remains valid by reversing adjacent swaps.

For k proposals on a common W, all early tests together cost expected
O(m log₂(2+k)) comparisons. Pool the at most 2km maximum requests
on m keys. Their answers suffice even to report a failing edge per
rejected feasible proposal. For the actual order the same argument
also pays for distinct external comparisons separately. At m = 0
the answer is fixed.

## Structure of the early answer classes

Read a proposed cover permutation backwards. A key can be appended
once all its ordinary successors have been read and its one
existential requirement, if any, has a witness among the keys read.
Include the given comparisons within W as ordinary requirements.
Eligibility persists when the set already read grows.

Consequently the family of reachable sets of keys is accessible
and union-closed. For union closure replay the second sequence after
the first, skipping repetitions. This is an antimatroid when the
proposal is feasible for the early order. Every reachable prefix
then completes by replaying any successful sequence. To test early
feasibility for free, keep taking any eligible key until finished
or stuck. The conditions describe every cover order giving that
answer without learning the individual last prerequisites.

These are verification and description results. We still need to
locate the correct answer among the candidate classes. Even with a
short certificate one cannot sum the costs of testing exponentially
many proposals and infer a linear bound.

## Checks

[CellStars.lean](../../LinearMatroid/CellStars.lean) proves the
outgoing and incoming rank witnesses, the clique lemma and uniqueness
of the outside neighbour from the slack interface. The identification
of the tight order with fundamental exchanges and the comparison
algorithms are written proofs. The [checker](../../scripts/check_cell_stars.py)
tests 1,520 feasible candidates on seeded six-label binary and uniform
matroids. It checks the graph and compares the compressed tests with
greedy on 254,380 candidate/order pairs and 54,869 early pairs.
