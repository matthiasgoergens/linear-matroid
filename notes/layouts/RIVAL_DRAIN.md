# Learning where the groups compete

[Variation of simplification nullity](../projections/CLASS_VARIATION.md) counts
exactly the misses of the two-outsider test and gives a linear
solver when a hidden layout permits one independent crossing.

Suppose we have chosen groups for separate [set-valued drains](../heaps/DRAIN_GREEDY.md).
We can allow every group to have the wrong number of winners, even
when their errors add up to a linear fraction of the ground set.
The useful question is how many **disjoint improving exchanges**
have to be live across a group boundary. We can find a good ordering
without knowing which exchanges improve, or any of the right counts.

Minimise with strict prices. Only weight comparisons are charged.
Choose a reference basis B by greedy in any concatenation of the
groups, using arbitrary orders inside. Any other basis with the
ordering property below also works. For every feasible exchange
B−b+x across different groups, draw an arrow b → x. Call it red
when x is cheaper than b. All arrows are public, their colours hidden.

Consider orders of the groups pointing **all** arrows forward. The
original concatenation works because a greedy loser is spanned by
the earlier winners. Equivalently every union A of initial groups
is B-tight, meaning r(A) = |B ∩ A|. Indeed this equality says every
outsider in A has its fundamental circuit inside A.

Define k by minimising, over these orders, the maximum matching
size of red arrows across any boundary. We count label-disjoint
arrows, even when several go between the same two groups.

**Theorem.** In expected O((k+1)n) comparisons one can learn all
cross-group red arrows and find a minimising order. Neither k nor
the order is supplied. For every boundary A of this order and
the unknown true optimum G,

    0 ≤ r(A) − |G ∩ A| ≤ k.

Given a drain for each group with maximum outstanding excess e
over all groups and steps, exact optimisation then costs expected
O(n 13^(2k+e)) additional comparisons. Alternatively solve each
group's interval minor separately and spend expected O(n 13^(2k))
on the merge. Include all costs of preparing B and producing drains
or solving groups. Structural search may take exponential time.

For singletons the merge is unnecessary and the scan budget is k.
For arbitrary groups the merge gives linear comparisons at fixed k
whenever the local calls together take linear comparisons. No
assumption is made about the density of red arrows **inside** groups.

## Discover the hidden graph before choosing the order

Fix a witnessing order for analysis. The red graph is k-degenerate.
In any induced subgraph containing an edge, look immediately before
the first group containing a remaining outsider z. Take a vertex
cover of the crossing red edges of size at most k by König's theorem.
If all neighbours of z are in the cover, z has degree at most k.
Otherwise choose a neighbour b outside it. Every remaining neighbour
of b is on the far side of this cut, hence in the cover. This argument
works because we omitted intra-group edges. Peeling one vertex at
a time shows that any m remaining labels induce at most km edges.

Try a budget h. On the active labels, each row asks for the cheapest
4h+1 eligible outsiders, stopping when exhausted. Each outsider asks
for the dearest 4h+1 eligible rows. Eligibility uses only the public
arrows between active labels. Use repeated [batched set extrema](../../THEORY.md#verification-and-sampling),
one round per position in these lists, removing previous answers
from the appropriate requests. Check each returned edge against
the requesting label. This takes expected O((h+1)m) comparisons.

A vertex with at most 4h red neighbours now knows all of them.
Record those edges and discard all such vertices together. If fewer
than half the vertices can be discarded, abort this trial. For h ≥ k
this cannot happen, since the sum of degrees is at most 2km.
On completion all red edges have been found regardless of the guess.
Find the best order by free enumeration. Try h = 0,1,2,4,… until
completion. Active sizes halve and budgets grow geometrically, giving
the stated cost. The algorithm never needs a witness order to peel.

## From red arrows to the optimum

Use the [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
from B−G to G−B, taking an order with B first as the reference.
Each pair is an improving exchange at B. At a group boundary A
the difference |B ∩ A| − |G ∩ A| counts exactly the matched arrows
crossing the cut. Internal pairs cancel and backward crossings are
impossible. This proves the boundary bound without finding the matching.

For example take independent rank-one pairs, each expensive member
in B, with singleton groups. Rows first gives a cut of width n/2.
Interleaving each row with its partner gives width one, although
**every membership bit in B is wrong**. Conversely take m independent
rows and m parallel copies of their vector sum, all cheaper than all
rows. Every row exchanges with every copy. The only admissible orders
put every row first, giving k = m although G replaces just one row.
Low width is sufficient and can greatly overestimate actual traffic.

## Inside one unordered report

Let A,D be the surrounding boundary sets and work in (M|D)/A.
Drain this group after inserting all its s labels. Deduplicate by
first report. Let Rᵢ be the cumulative set after i extractions and
Pᵢ the i cheapest in the group. The contract gives Pᵢ ⊆ Rᵢ and
|Rᵢ| ≤ i+e. Flatten the batches in any order internally.

For a prefix X of j flattened labels put i = max(0,j−e).
Then Pᵢ ⊆ X since the first i batches finish by position j
(or i is zero). Thus X extends a tight local price prefix by at most
e labels, even halfway through an unordered batch. More precisely
take the largest i with |Rᵢ| ≤ j, giving a computable bound j−i.
Empty batches help. No lifetime corruption bound is used.

By the [two boundary inequality](GAP_MERGE.md#one-inequality-for-moving-a-cut)
the global deficit at A ∪ Pᵢ is at most 2k. Adding a label increases
rank by at most one and cannot decrease the number of global winners.
So the concatenated layout has depth at most 2k+e. Apply the
[depth scan](DEPTH_SCAN.md) once. If instead we have exact local
answers, place local winners first in each group. Every internal
prefix is then locally tight, so 2k suffices.

One may also scan each group separately at its own excess eᵢ and
then merge, for expected O(Σ sᵢ 13^eᵢ + n 13^(2k)) after preparation.
Only the sum matters, so rare large budgets need not tax other groups.

## What a fixed error rate buys

For a fresh drain, e ≤ floor(εs). With ε = 1/100 the first possible
ambiguity is at size 100. With ε = 1/3 it is at size three. The proof
holds for every rate and has no critical contraction threshold.
For any ε < 1/2 a two-label drain determines the pair comparison.

Fixed ε alone does **not** bound e on growing groups. In fact any
particular report transcript with excess e admits at most (e+1)^s
hard orders. At step i the next label must be in Rᵢ and i−1 of those
labels have already been used. Consequently producing bounded-excess
reports on one unrestricted large group takes Ω(s log s) comparisons
in the worst case, by counting leaves under uniform orders, also in
expectation for always-correct randomised algorithms. A useful next
step would tolerate a constant **fraction** of extra reports by
using the matroid structure within a group.

[Lean](../../LinearMatroid/RivalDrain.lean) checks the cut-cover peeling
step, the halving inequality, coverage for a cut through a batch,
and the deficit bound from the rank interface given tightness and
the extra labels. The graph algorithm, matching application and
complexity arguments are written proofs.
[Finite checks](../../scripts/check_rival_drain.py) use direct graph and rank
operations, checking every gap and running the recursive scan at
budgets up to four.
