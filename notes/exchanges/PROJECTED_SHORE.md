# A projection in place of all predecessor searches

[Shared deadlines](SHORE_ANCHORS.md) extend this method to comparable
outside labels using selected sets of prerequisites.

[One gate](SHORE_LAYERS.md) breaks the 2m conclusion without the
Hasse hypothesis. A sequence of layer solves recovers the rate for
bounded-height outer sets with no label between two cover members.

Let P be the strict comparison order so far in a minimum-basis
problem. Assume W meets every [possible exchange](SWAP_COMPONENTS.md)
and every edge of the Hasse diagram of P. Write m = |W| and
C = E−W. Equivalently to the second assumption, between every two
comparable members of C there is a member of W. In particular C
can be an antichain of any size.

**Theorem (written proof).** With H = 1 + log* m and m ≥ 1, exact
optimisation takes expected

    O(m H log₂(2H))

additional comparisons on every input. At m = 0 use any extension.
Unweighted work is free. One auxiliary solve comparing only W
leaves at most **2m** undecided labels in C.

This removes the m log₂(2+|E|/m) set-extrema term of
[two extreme orders](FREE_SHORE.md) under the Hasse hypothesis.
For example the uniform family there with an extra label after
each (r−1)-subset now qualifies even when there are exponentially
many extras. The point is that we never identify all those maxima.
For an arbitrary exchange cover without the Hasse assumption the
earlier bound still applies.

## 1. What a fixed W prefix tells us

A context for x is a P-ideal just before x can enter. The winning
bit of x in C depends only on the W part I of its context, and
is nonincreasing in I. Indeed if the W parts of contexts A,B are
nested in that order, grow A to A ∪ B topologically. Every added
label lies in C, so a strict drop would witness a forbidden exchange
with x. Diminishing returns from B to the union proves the claim.

Call x optional at I if all its W predecessors are in I and all
its W successors outside. For any ideal lifting I (having W part I)
we can insert or remove x at will. Every C predecessor is forced
present by an intermediate W label, and every C successor is
forced absent. This is where the Hasse hypothesis enters.
Write d_x(I) for the winning bit when x is optional.

## 2. Solve one projected problem

Choose any public extension and let v be its greedy basis vector.
On P-ideals A put

    s(A) = r(A) − v(A),        h(I) = min_{A ∩ W = I} s(A),

where I ranges over ideals on W and the minimum uses P-ideals only.
Every I has a lift by downclosure. This is the
[slack projection](../batches/IDEAL_DROPS.md#2-project-away-a-cover-without-evaluating-illegal-sets).
The function h is integer submodular, with h(∅)=h(W)=0.
Let g be its greedy increments in the hidden W order.

**Price.** We have ‖g‖₁ ≤ 2m. Follow the greatest minimising lifts
along the true W prefixes. They are nested by uncrossing. Refine
them into a legal order including any initial and trailing labels.
Each g increment is a sum of greedy bits minus forecast bits over
a disjoint segment of that order. By [exchange cover](EXCHANGE_COVER.md)
the lifted basis misses at most m members of the forecast, since
the disjoint witness pairs all meet W. Summing absolute values
proves the bound.

Shift h by a modular term to make it monotone on ideals and represent
it by [symmetric copies](../batches/COUNT_COVER.md#optimising-the-helper).
Forecast just the shift. The absolute error on the m counts is at
most 2m. [Count repair](../repair/ROOT_REPAIR.md) gives g within the
stated comparison bound. The number of copies has no effect.

## 3. A pivot for each undecided forecast loser

Keep every W order giving g. These are precisely the extensions of
a poset Q on W: the tight ideals h(I)=g(I) are closed under union
and intersection, contain the true prefixes and form the ideals
of Q. To see this take the intersection of all tight ideals
containing each key as its required weak predecessors. Every ideal
of these requirements is a union of tight ideals. Q extends P on W.

Call a full ideal A tight if s(A)=g(A ∩ W). This slack is again
nonnegative and submodular. The tight full ideals project exactly
to Q-ideals. For a Q-ideal I let T(I) be its greatest tight lift.
For x in C let D_x be the W part of the least tight full ideal
containing x (the full ground set is tight). Then

    x ∈ T(I)   iff   D_x ⊆ I.

Necessity follows by intersection. For sufficiency take the union
of the least tight ideal with any tight lift of I.

For an optional forecast loser x (v_x = 0) the test has a concrete
meaning. If d_x(I)=1, removal of x would strictly improve any lift
containing it, so x is absent from T(I). If d_x(I)=0, insertion is
free, so x is present in T(I).

Now take a forecast loser whose membership is still undecided among
full P extensions with W order extending Q. There are Q-ideals I,J
at which x is optional with d_x(I)=1 and d_x(J)=0. Hence D_x is
contained in J but not in I. Choose a Q-maximal w of D_x outside
I. Such a choice exists because I is an ideal. Put

    U = W minus the Q-upset of w (including w),    V = U ∪ {w}.

Then I ⊆ U, and D_x ⊆ V since no strict successor of w belongs
to D_x. Both U and V are Q-ideals. At U the label x has all its
W predecessors and cannot have a W successor present, since it is
absent from T(U). At V the only new possible obstruction to being
optional would be x preceding w in P. But w belongs to D_x ⊆ J,
where x is optional. Thus

    d_x(U) = 1,          d_x(V) = 0.

**No two such labels can choose w.** Take the P-downclosure of V
and remove w to obtain S. This is an ideal with W part U, since
w is maximal in V under P. Both candidate labels are absent and
available at S, and remain available at S+w. Both raise rank over
S but neither raises rank over S+w. Consequently together they
raise rank over S by exactly one. This is a possible exchange in C,
a contradiction. This charges at most m undecided forecast losers.

## 4. Reuse the same answer for winners

Reverse P, take the dual matroid and complement v. Dual slack on A
is exactly s(E−A). The projected function on I is h(W−I). Its greedy
vector in reversed order is −g. Thus the same retained orders,
reversed, are precisely the ones in the dual argument. Possible
exchanges are preserved by complementing the witnessing square.
At most m forecast winners are undecided too.

Enumerate the fixed bits, contract fixed winners and delete fixed
losers in C. Solve the remaining minor of size at most 3m by the
[ordinary algorithm](../general/FUTURE_TREES.md). This proves the
theorem. The open issue is handling comparable optional labels:
a zero-price insertion can then require paying for a predecessor.

## Verification boundary

[ProjectedShore.lean](../../LinearMatroid/ProjectedShore.lean)
checks the tight inclusion criterion given least and greatest lift
properties, the marginal tests and the common-step collision proof
from the rank axioms. The projection algorithm, choice of maximal
prerequisite and total bound are written proofs.
The [finite check](../../scripts/check_projected_shore.py) enumerates
5,276 cover orders on 250 seeded six-label uniform and binary
instances and their duals. It tests 1,274 distinct projected vectors
within the instances, including 635 pivot assignments. In 80 of the
250 instances C contains comparable labels.
