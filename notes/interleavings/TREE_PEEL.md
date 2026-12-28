# Choosing the trees and pricing incomplete evidence

Suppose we have a prior on weight orders. We want one public tree to
serve different exchanges in different orders. Two questions arise.

1. Which requests can share a tree? There is an exact peeling test.
2. How many losers can win if we learn only some of the requested
   inequalities? There is an exact rank test for bipartite requests.
   It survives the exceptional endpoints of the tree algorithm.

Both tests use only free computation in the comparison model. The
second can give a constant learning rate without fully witnessing
even one rejection.

## Choosing a common tree

A request i has a nonempty support Cᵢ and a test on supersets of Cᵢ.
An accepted set stays accepted on shrinking towards Cᵢ. We want a
rooted tree of labels in which the smallest node containing each
support passes its test. Nodes are identified with their leaf sets.

For example, for each possible order P choose any subset of its
fundamental exchanges b → y from the greedy minimum basis to an
outsider. Make a separate request for each (P,b,y), supported on
{b,y}. Give each label its first time of being spanned by a prefix
of P. Accept a hull S if at most k distinct times in S exceed the
time of y. The [tree comparison lemma](../trees/RANK_SLACK.md) serves all
these requests in the actual order outside δm exceptional endpoints
in Oδ(m log(2+k)) comparisons on m leaves. It never sees P.

**Criterion.** Connect requests whose supports intersect. In each
component form the union of its supports. Remove any request accepting
its component union, recording the union as its node, and recompute
components. Success is equivalent to existence of a tree, regardless
of choices. Equivalently every nonempty connected subfamily has a
request accepting its union.

Indeed in any solution the hulls for a connected subfamily have a
largest member. Maximal distinct hulls would be disjoint and separate
the subfamily. The request owning the largest hull accepts the union
by shrinking. Conversely, components only split and lose labels.
Thus recorded nodes are laminar. Add a root and singleton leaves,
identifying duplicates. Each actual hull is contained in its recorded
node and still passes. A stalled component certifies impossibility.
This takes polynomial time in an explicit list with efficient tests,
though the list over a prior can be enormous.

The [Lean proof](../../LinearMatroid/TreePeel.lean) represents trees by
laminar witnesses. When reinstalling a removed request it intersects
the remaining witnesses with their respective component masks.
The theorem `times` specialises the criterion to distinct times.

For ordinary circuit rank tests r(S) ≤ r(Cᵢ)+k there is a shortcut.
For each i join all circuits on the list of rank at most r(Cᵢ).
Test i on the resulting component containing it. Necessity follows
by applying the criterion there, since i has the largest allowance.
Sufficiency follows by choosing a highest-rank member in any connected
subfamily. This shortcut does not require any ordering of the weights.

### Obstructions can be long even for genuine exchanges

Take a graph with a hub, a vertex v and h ≥ 3 other vertices uᵢ.
Use spokes s from the hub to v and tᵢ to each uᵢ, plus edges eᵢ
from v to uᵢ. Indices are cyclic. In order i put s and all spokes
except tᵢ and tᵢ₊₁ first, then eᵢ, then tᵢ, then tᵢ₊₁, then the
remaining edges. Request s → tᵢ. This is a genuine exchange since
the fundamental cycle is the triangle with s and eᵢ.

At k=0 the only blocking spoke for request i is tᵢ₊₁. All requests
meet at s. The whole list stalls, yet every proper nonempty sublist
has some i missing its successor and can peel. Thus even for graphic
matroids and pair supports there is no bounded obstruction size.
At k=1 the star tree works. This example concerns the exact hull
test alone. Comparing s with every tᵢ directly is cheap.

## How many targets can win together?

Fix any matroid. Let D be target labels, each with a set R(y) of
sources outside D required to precede y. Consider sequences of
distinct targets y₁,…,yₗ. At each step require

    yᵢ is not spanned by {y₁,…,yᵢ₋₁} ∪ R(y₁) ∪ … ∪ R(yᵢ).

Write b for the maximum length of such a sequence, allowing zero.
This is exactly the maximum number of targets in a greedy basis
over all orders satisfying the requirements. Read the winning
targets in order for one direction. For the converse, immediately
before each listed target insert all its still missing sources.
Finish with all remaining sources, then the rest. The disjointness
of targets and sources makes this schedule legal.

**Robustness.** If an order Q satisfies just the requirements whose
two endpoints are outside Z, at most b + r(Z) targets win. Contract
Z, keeping its labels as loops. All contracted winners are original
winners and the total count drops by r(Z). Read the remaining target
winners in order. None is in Z. At each step all required sources so
far are earlier or in Z. Independence at this step over the entire
earlier prefix plus Z gives the sequence test by diminishing returns.
[Lean](../../LinearMatroid/Promotion.lean) proves this inequality for any
upper bound on run length, even without disjointness.

**Example.** Work over the binary field with independent vectors
a₁,…,aₕ,c₁,…,cₕ. Add targets yᵢ = aᵢ + c₁ + … + cₕ. Put the
independent vectors first in the true order. Request only aᵢ → yᵢ.
Every target can win individually. The unrequested exchanges between
the c's and the y's contain a perfect matching. Yet b=1. After the
first target and its source, their sum gives the common vector,
so each subsequent source spans its target together with that sum.
The same argument works with arbitrary independent private vectors
and any fixed common nonzero vector in the span of the c's.

## A sufficient condition for linear comparisons

At any prior with membership variance above n/192, let a_y be the
initial probability of winning. Allow a preparation of expected O(m)
comparisons for a fixed scale m. At each leaf choose trees of total
volume at most m, using the peeling test on requests across the
remaining orders. Use constant k. For each actual order P choose
targets D among its losers on these trees and take as R(y) the
union of requested winning sources for y, optionally adding winners
already certified cheaper by the preparation. These choices and the
resulting b can depend on P. Only the trees must be public.

A sufficient condition, for some absolute η > 0 and m > 0, is

    E [ Σ_{y in D} a_y − b ] ≥ ηm.

Indeed run the tree tests with δ=η/2 and union the exceptional sets.
Draw an independent order Q from the posterior after all comparisons.
Its expected number of winners in D given P and the transcript is
the sum of the posterior marginals q_y over D. Robustness bounds
this by b + δm. Thus the expected sum of a_y−q_y over D is at
least ηm/2. Since |D| ≤ m, Cauchy–Schwarz gives expected total
squared marginal movement at least η²m/4. This suffices by
[posterior learning](../prediction/POSTERIOR.md) if available at every such prior.

The new freedom is to trade requests against a *joint* rank cost.
Removing requests can break a stalled component while barely raising b.
The example shows why counting targets with incomplete support or
matching their missing exchanges can overcharge this cost. We lack
a universal bound on the tradeoff. The probabilistic reduction and
the converse scheduling argument are written proofs.
