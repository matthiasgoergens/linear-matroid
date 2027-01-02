# Coordinating Hall tests by adjacent swaps

[The rank-four result](HALL_TWO.md) removes the maximality condition on the two remaining winners.

[The three-column timing argument](HALL_TIMING.md) excludes failure when T consists of two maximal winners.

Fix [the one-sided matching problem](HALL_DELAY.md). We minimise.
The first basis G has answer order A extending the public order P.
The other order p gives H. Take S ⊆ G−H and T = G−S.

Write N for the partners of S in H. A partner x has some y in S
with y before x in A, x before y in p and a possible exchange under
P. Put X = H−N. Since both bases have the same size, the desired
inequality |N| ≥ |S| is exactly

    |X| ≤ |T|.

**We can use different first orders for different parts of X.**
The links that require coordination are shared possible dot partners
in T. Even within a part, only certain adjacent swaps matter.

## The swap test

For x in X and an A-ideal K, write Fₓ(K) for the rank gain of x
over the union of K and the strict p-prefix of x. Along any
A-extension q this bit starts at one and ends at zero. Its unique
drop is the [dot](EXCHANGE_COVER.md) of x. The drop label belongs
to G. Different x have different drops for a fixed q.

For y in S and t in T add a constraint t → y for x only if

* y does not precede x in A,
* t equals x or precedes x in A, and
* there is an A-ideal K where y and t are both available and

      Fₓ(K) = 1,    Fₓ(K+y) = Fₓ(K+t) = 0.

The last condition says exactly that consecutive y,t after K can be
swapped to change the dot of x from y to t. It also implies a
[local exchange](LOCAL_HALL.md) between y and t. Both are available
after adjoining the p-prefix since neither can already be present.
Both kill the same live marginal, making them parallel nonloops.

**Lemma.** If x drops at y in S in an A-extension q, some constraint
for x runs backwards in q.

*Proof.* Let B be the q-prefix of y. The dot gives a possible exchange
of y with x and puts x earlier in p. Hence y cannot precede x in A,
since x is outside N. Starting at B, adjoin the A-predecessors of x
in topological order and then x itself. Stop at the first drop of Fₓ.
Call the trigger t and the ideal immediately before it K.

The trigger is new, comes after y in q and wins in the A-extension
that lists the scanned predecessors first. Indeed it raises rank even
over the enlarged prefix including B and the p-prefix. If t equals x
then it belongs to H, hence lies outside S. Otherwise it precedes x
in A, follows x in p and can exchange with x over the enlarged
prefix. Thus t in S would make x a partner. In both cases t is in T.

Meanwhile y remained available throughout since it was never scanned.
Adding y still kills the marginal by diminishing returns from B.
This gives the swap at K and q violates t → y. ∎

This proof includes the case x in G. There is no need to assume that
its dot is x.

## Where orders have to agree

Join x in X to t in T if some A-extension makes x drop at t. Use
connected components of this bipartite graph. For each component
separately take A on the whole ground set and add only the constraints
of its own x labels.

**Theorem.** If every resulting digraph is acyclic, then |N| ≥ |S|.

Choose a topological order separately for each component. The lemma
puts every drop in T. Within a component dot uniqueness prevents
collisions. Across components a collision would itself connect them.
This injects X into T. Discarding k columns of X before this test
costs at most k in the Hall inequality.

More precisely, a genuine failure has an inclusion-minimal subset
C of X with fewer possible T drops than columns. Its neighbourhood
has size |C|−1, its bipartite graph is connected, and every neighbour
has at least two incident columns. Indeed deleting any one column
must leave at least |C|−1 neighbours. A disconnected graph would
have a smaller deficient part. The constraints of C together with
A must cycle by the same injection argument restricted to C.
A cycle needs at least two distinct T vertices, since no single
added arc closes an A-path. In particular |C| ≥ 3.

These tests are for the proof. Computing N itself already decides
the numerical Hall inequality for a given S. The aim is to restrict
the structure of a possible counterexample.

## A cycle that disappears with separate orders

Take four independent binary columns a,b,c,d. Add

    w = a+d,    v = b+c,    x = d,    u = c.

The public order has only a < c and b < d. Take G = {a,b,c,d} and

    p = w v x u a b c d.

Then H = {w,v,x,u}. Take S = {a,b}. Its partners are w and v.
For example a can exchange with w after b,d. The copy x cannot
partner a since a does not precede x in A, and it cannot exchange
with b since they are in distinct summands. The other cases follow
by symmetry.

For x, take K = {b}. Both a and d are available. Over b,w,v the
column x is live, but either a or d kills it. This adds d → a.
For u, take K = {a} and obtain c → b. Together with the public
comparisons this gives a cycle. In fact a single order cannot
place both dots in T. Over w,v the pairs a,d and b,c each become
parallel, so x drops at the earlier of a,d and u at the earlier
of b,c. Adding x to the prefix for u leaves the second pair live.

Yet the only possible T drops of x and u are respectively d and c.
We can put b,d first for x and a,c first for u. This example uses
a direct sum to isolate the order conflict.

## Formal scope

[HallSwitch.lean](../../LinearMatroid/HallSwitch.lean) constructs an
early extension, proves the common-ideal swap witness (`move`), proves
the single-order inequality (`switchHall`) and constructs the injection
for separately chosen orders (`separate`). The graph formulation,
minimality deductions and example are written arguments. We have
not ruled out a deficient connected set of columns.
