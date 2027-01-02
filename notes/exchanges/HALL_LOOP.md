# Reusing a branch on a single cycle

[Reordering](NESTED_SCANS.md#a-stronger-single-cycle-restriction) forces a later losing exchange for every second-cell maximal cycle column.

Use the [forest notation](HALL_FOREST.md). We study a minimal
deficient set C of columns in the auxiliary graph joining x in X to
its weak A-ancestors B(x) in T. Write W for its neighbours. The
graph on C and W is connected, |C| = |W|+1 and each winner has
degree at least two.

**Single-cycle obstruction.** Suppose this graph has exactly one
cycle. Let x be the latest column on the cycle in the second order p.
There must be a column y off the cycle and a label z such that

* x precedes z precedes y in p,
* z loses in p and precedes y in A,
* x and z can exchange under the public order P.

In particular a single cycle cannot suffice if the latest column of
C lies on it. Nor can it suffice if all later labels in the earlier
ancestor sets of off-cycle columns win in p. These are necessary
conditions, not a construction of a failure.

The argument uses an independent branch for each possible trigger of
x. Two branches can use the same columns, even a whole common subtree.

## An auxiliary observation about the forest proof

Write ↓v for a weak A-downset, Iᵥ for its strict part and
Rᵥ = {i in Iᵥ earlier than v in p}. Call Rᵥ ∪ {v} the set contributed
by column v.

On any subfamily of columns whose full B incidence graph is a forest,
choose for each column v an A-ideal Jᵥ ⊆ ↓v such that

    v ∈ cl(Rᵥ ∪ Jᵥ).

Then the columns can be matched even to T ∩ Jᵥ. Here is why the
[forest proof](HALL_FOREST.md#reduce-to-a-tree-of-columns) still
works. Shrink each Jᵥ to an inclusion-minimal such ideal. A maximal
label i of that ideal must win in G, since appending it last makes
it the trigger and it raises rank even over the smaller strict
prefix. If i were in S, it would differ from v, follow v in p and
give a forbidden partner. Thus Jᵥ is a union of weak downsets of
its T labels.

If matching fails, take a minimal deficient subfamily for these
shrunk neighbourhoods. Its tree has each retained winner of degree
two. The winners are incomparable since the neighbourhoods are
downward closed within T. No omitted incidence of the full graph
can connect two vertices of this tree. Furthermore a winner outside
the tree cannot touch two of its columns, since that too would
complete a cycle in the full forest. These are precisely the
properties needed in the initial gain argument of the forest proof.
The same recursive scans contradict deficiency.

## What a branch supplies

Take a nonempty set Y of columns whose full incidence graph on Y
and its neighbours is a tree with one boundary winner t of degree
one. All other winners have degree two in this tree. Degrees outside
the tree do not matter. Root at the column touching t. Orient away
from t, so each column has an incoming winner. The number of
columns equals the number of winners.

**Branch lemma.** The boundary winner is spanned by its strict
A-predecessors and the sets contributed by the branch columns.

At each column v use the seed Eᵥ consisting of Rᵥ and everything
contributed by its proper tree descendants. We first check v is
live over Eᵥ. It is enough to do this for the root, since a rooted
subtree is itself a branch. Let U be the union of the weak downsets
of the proper descendant columns. The intersection J = U ∩ ↓v
excludes t. It also excludes v, since t weakly precedes v.
If v were spanned by Rᵥ ∪ J, apply the auxiliary observation to
the whole branch, using J at v and the full weak downsets at the
other columns. The boundary would disappear, leaving fewer winners
than columns. Hence v is live there. The [two-order argument](HALL_FOREST.md#why-a-nonroot-starts-live)
extends this gain to Rᵥ ∪ U and thus to Eᵥ.

Now scan the full weak downset of each column with the incoming
winner as early as possible. Each column chooses a trigger among
its incident winners. No internal edge can be chosen by both ends,
by the same nested prefix argument as in the forest proof. The
boundary must therefore be chosen by the root. Its trigger square
gives exactly the asserted span, since its scan prefix is Iₜ.

## Cutting the cycle

There is exactly one winner d of degree three, by edge counting.
It lies on the cycle. Otherwise removing d would leave two tree
components away from the cycle. Each has one more column than
winner, by counting its internal degree-two winners as edges.
Together with d these give a proper deficient subfamily.

For any cycle column x, each incident winner t has a branch
avoiding x with boundary t.

* For an off-cycle edge take the tree on the other side.
* For t = d follow the third edge of d into the attached tree.
* For any other cycle winner follow the cycle away from x up to d,
  then take that same third edge. Include all trees attached to
  the columns along this route.

In the last case the unused continuation of the cycle at d is
omitted. Thus d has degree two in the branch. The two directions
around the cycle can reuse the attached tree at d.

Let E be Rₓ together with everything contributed by the other
columns of C. If x is absent from E, then E is a P-ideal leaving
x available. If x were live, scan ↓x. A trigger at an S label
would be a partner. A trigger at any t in B(x) is impossible by
the branch lemma, since E contains the branch contributions and
the scan has already inserted Iₜ. But the scan must kill x.
Consequently E spans x.

## Finding the later loser

For x latest on the cycle, x is absent from E. Indeed it cannot
belong to Rᵧ for another cycle column by timing. If it belonged
to Rᵧ for an off-cycle column then both cycle neighbours of x
would also touch y, giving another cycle.

Stably move E to the front of p. This respects P and makes x lose.
By the [direct exchange theorem](../../LinearMatroid/DirectExchange.lean)
some label z winning in the new order and losing in p exchanges
with x under P and crosses it. Thus z belongs to E and follows x
in p. It cannot itself be a column in C because those win in p.
It belongs to Rᵧ for some y later than x, proving the claim.

## Scope

[HallForest.lean](../../LinearMatroid/HallForest.lean) proves
recursive supply from valid scans and nested prefixes.
[HallLoop.lean](../../LinearMatroid/HallLoop.lean) proves the
reuse argument and extracts the later loser by constructing the
reordered extension. The forest reduction, branch construction and
cycle counting are written proofs. The case of an appropriate later
loser off the cycle remains open.
