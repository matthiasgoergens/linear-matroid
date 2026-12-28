# Guess a comparison and split on the answer

Take a matroid M and the known comparison order P. Minimise with
strict weights, using public IDs for ties. Replace M by its
[ideal extension](ESSENTIAL_IDEALS.md) J, which has exactly the same
greedy answer on every remaining order.

**One guess.** Add one comparison a before b and construct the new
ideal extension N. Solve N with the real weights, getting Y. Even
if the guess is **wrong**, Y is tight at the real optimum G of J:

    |G ∩ Y| = r_J(Y).

Consequently we can finish with two independent ordinary problems,
the restriction of J to Y and the contraction of Y in J. Their
answers give G on the respective sides. No compatibility promise
about the guess is needed. In particular with the empty transcript
the two minors are minors of M itself.

More generally we can guess *all* of one set before *all* of another
in one step. We can also use an unrelated auxiliary matroid under
the local test below. The two-minor reduction even works when the
auxiliary basis has a different size.

## Exactly which auxiliaries split?

For now take arbitrary J and N on the same labels. Draw a directed
edge b → x if some contraction S makes b,x parallel nonloops in J,
but makes b a loop and x a nonloop in N. That is, over S the three
increments for b, x and the pair are 1,1,1 in J and 0,1,1 in N.
Call these conflicts. They can be found without weight comparisons.

**Theorem.** Every order gives a tight split if and only if there
are no conflicts. For one order, let Y be the N answer. Keep only
conflicts from outside Y to inside Y with b cheaper than x. Then

    r_J(Y) − |G ∩ Y| ≤ maximum matching size of the retained graph.

An upper bound is available without more comparisons by keeping
all directions still possible under the transcript. This works
even if the auxiliary matroid was selected adaptively.

**Proof.** Stably move all Y labels ahead of all other labels by
adjacent swaps. The N answer stays fixed. Indeed moving a winner
ahead of a loser keeps the winner independent and the loser spanned.
At the end J takes r_J(Y) labels from Y. Each swap that changes
the J answer replaces a winner b outside Y by a winner x inside Y.
It can do so only when b,x are parallel nonloops after contracting
the preceding prefix in J. In N, b lost before x won. This is
exactly a conflict. Every change is in the same direction, so no
endpoint can be charged twice. The changes themselves form a matching.

Conversely put a witnessing S first, then b, then x. In the N
answer b loses and x wins. Swapping this pair increases the J count
in Y by one without changing Y. Hence the original count was deficient.

## What the two solves give

Let δ denote the left side of the matching bound. Solve J restricted
to Y and J/Y, retaining the real order on both. This computes the
greedy answer after the stable move. It differs from G in **exactly**
2δ bits. Thus zero conflicts give the exact solution. In general
[repair](../general/KEY_SEAL.md) costs expected O(n + P₀δ) further comparisons,
where H = 1+log* n and P₀ = O(H log₂³(2H)). This bound includes
neither the auxiliary solve nor the two minor solves.

We can also skip both minor solves and use Y directly. Its exact
number of wrong bits is

    |Y| − r_J(Y) + r_J(E) − r_J(Y) + 2δ.

Only δ is unknown after the auxiliary solve. In the conflict-free
case the two terms are the corank and rank of the two subproblems.
This lets us change strategy after seeing Y. For example, solve
one easy minor and predict the other by all winners or all losers,
paying repair only for that side's errors. When both sides have
small rank or corank, use the better constant prediction per side.

Conflict-freeness is hereditary under simultaneous minors. A witness
after contraction lifts by including the contracted labels in S.
For conflict-free J,N we also get an exact formula for the worst
number of extra winners in N, maximising over all orders:

    max |Y − G| = max_X [r_N(X) − r_J(X)].

For the upper bound take X = Y. For the lower put X first.
The worst number of missing winners is that same maximum plus
r_J(E) − r_N(E). We cannot just exchange J and N in the maximum.
For example, relaxing a parallel pair plus a coloop to uniform
rank two can lose the coloop even though r_J never exceeds r_N.
This is a case where the [variation](../adaptive-tests/PROJECTED_VARIATION.md) is
just the peak of the error.

## Why one comparison works

Let A be a P-ideal and B an upward closed set. Impose the additional
rule on quotas that meeting B requires containing A. For a single
comparison take A the weak predecessors of a and B the weak
successors of b. For a rectangle of comparisons take the corresponding
closures of the two sides. Write j for the old ideal extension rank.
The updated rank is

    r_N(X) = min(j(X ∪ A), j(X − B) + |X ∩ B|).

Indeed the old formula minimises r_M(I) + |X − I| over P-ideals I.
For the first branch minimise over I containing A. A minimiser for
j(X ∪ A) can be enlarged by A at no increase in cost, by unit rank
increments. For the second branch minimise over I avoiding B.
A minimiser for j(X − B) can have B removed at no increase in cost.
These two branches exhaust the permitted ideals.

The first branch has zero increment whenever j has zero increment,
by diminishing returns. The second has unit increment whenever j
has unit increment, by restriction or by the explicit count.
If b,x are parallel nonloops over S in J, the second branch therefore
increases equally for either singleton. In the first branch adding
both gives the same value as either singleton, since the second
increment in J is zero in either order. Their minimum gives equal
singleton increments. This proves the no-conflict test.

**Cost of the auxiliary solve.** Solve J/A on the complement of A
and J restricted to the complement of B. Call the first answer D
and adjoin B to the second answer to get U. The increment properties
give D ⊆ G ⊆ U. On every prefix X the formula becomes

    min(|X ∩ D| + j(A), |X ∩ U|).

Thus Y consists of D and the j(A) cheapest labels of U − D, by one
ordinary selection. This is the [Higgs lift recipe](../structure/QUOTIENTS.md).
For a single guess on a large transcript the sets A,B can be large,
so the auxiliary calls can be small. If A and B partition the ground
set their total size is n. If both are the entire ground set this
reduces to ordinary rank selection, with no auxiliary calls.

## Why this does not yet give the general linear algorithm

The two final minors together still contain n labels. Repeating a
balanced selection split can pay linear cost per level. Also a
second unrelated guess can destroy tightness for the original J.

For instance let a be a coloop, z a loop and b,x a parallel pair.
Start with no comparisons and impose a before b and x before z.
The surviving nontrivial quota is at most one of x,z, besides
total rank two. On real order z,x,b,a the new answer is z,b and
the original answer is x,a. The set {z,b} has original rank one
but contains no original winner. Here S = {z} witnesses the conflict
x → b. Each guess alone passes the theorem.

The useful search question is whether a cheap auxiliary solve can
expose many tight cuts **simultaneously**. Any collection of
conflict-free auxiliaries gives tight sets at the same G. Tight
sets are closed under union and intersection by submodularity.
Order the distinct membership signatures with strict supersets
first. Each prefix of cells is a union of intersections of the
tight sets (use E for an empty intersection). It is tight. Thus
each cell can be solved independently after contracting earlier
cells, with one ordinary minor per cell. The challenge is paying
for the auxiliaries only once across all those cuts.

## Formal scope

[Lean](../../LinearMatroid/ParallelSplit.lean) proves a vertex-cover
version of the deficit bound, the rank update, the local test for
a minimum of two such branches and the exact single-rectangle
rank equality. The Lean proof uses a cover of all outside-to-inside
conflicts, without the cheap-first filter. It keeps those extra
labels in a restriction and restores omitted N losers one by one.
The matching refinement, converse, example and cost analysis above
are written arguments.

[Exhaustive checks](../../scripts/check_parallel_split.py) cover all 4,624 ordered
pairs of labelled four-element matroids on every order, all 17,408
single-rectangle updates from the empty transcript and the two-guess
counterexample. They caught an incorrect symmetry assumption about
the reverse error in an earlier draft.
