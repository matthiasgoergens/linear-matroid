# Predicting with a sequence of provisional exchanges

Fix a basis B. A plan lists disjoint pairs (b,x), a remaining row and
outsider at each step. Require only that x can replace b at the current
basis. **Always contract x and delete b** before the next step, keeping
the remaining rows as basis. These are provisional minors. The plan
may stop early. Everything about its legality is unweighted.

Predict the cheaper member of each pair, even when this contradicts
the provisional contraction. One comparison per pair suffices.
Here is an error guarantee using a graph on the original labels.

At each step let Y be the other rows replaceable by x and Z the other
outsiders that can replace b. Choose one of two tests in advance,
with inequalities denoting increasing weight and applying to all
members of the sets.

* Reciprocal test. Require x < Z and Y < b.
* Separation test. Require b < Z, Y < x and Y < Z.

Draw an undirected edge for each **failed inequality** in the plan.
Use just these comparisons, without taking a transitive closure.
Let c be the minimum vertex cover size of this graph.

**Theorem.** At most 3c predicted winners are wrong. The algorithm
need never find a cover, or even check the tests. If the final minor
has a unique basis we may also predict all its rows with the same
bound. The predictions together need not be independent.

All tests of a given plan can be verified in expected O(n) comparisons
by a single batch of [set extrema](../../THEORY.md#verification-and-sampling)
on the Y and Z sets, followed by a scan. They are known before doing
any pivots. With just reciprocal tests the bound holds simultaneously
for every shuffle preserving the orders inside B and its complement,
since even the failed comparisons are then unchanged.

## Why both tests work

A passing pair contributes its cheaper endpoint to the optimum, and
the optimum on the other labels is exactly the optimum after the
planned contraction and deletion. For the reciprocal test this follows
from [rectangular rank matching](RANK_PROFILE.md), including when the
row wins. The matching with that dot removed is unchanged.

For separation, x < b implies reciprocity. Suppose b < x. Take a
cheap prefix and let A be its labels other than b,x. In the residual
minor this prefix has rank r(A+x)−1. We claim the original rank is
this plus the indicator that the prefix contains b.

* Before b, no Z has appeared. A lies in the span of B−b and both
  b and x raise rank over it.
* Between b and x we need r(A+b) = r(A+x). If no Z has appeared
  use the same argument. Otherwise all Y have appeared and the
  fundamental circuit makes b and x span each other over A.
* From x onwards all Y have appeared and b adds nothing over A+x.

Taking successive differences proves the claim. On a balanced uniform
matroid with every row cheaper than every outsider, separation permits
any pairing in any sequence. Reciprocity alone demands the dearest
remaining row and cheapest remaining outsider each time.

## Why a hidden cover works through changing minors

In the proof alone fix a cover C. At each step consider the exact
optimum of the current planned minor with the **remaining** cover
labels fixed to the reference decisions, including covered rows and
excluding covered outsiders. Lift those fixed decisions. Initially
this changes at most c winners by the
[forced-change bound](IMPROVING_CUTS.md#why-one-covered-label-costs-at-most-one-mistake).

If neither endpoint is covered, the test passes after fixing the cover.
The exchange graph at the remaining reference basis is the induced
graph, by the definition of these basis minors. In particular any
surviving failed inequality would miss the cover. The fixed constraints
commute with the planned pivot. Thus the cheaper prediction is correct
for this temporary optimum, and all subsequent optimum bits agree
with the next temporary problem.

Otherwise pay one possible mistake on the pair itself. **At most one
new winner can appear on the tail.** To see this, both temporary
problems have identical constraints on cover labels outside the pair.
Remove those common constraints by taking their minor. Write L for
the free tail. After the pivot we run greedy on L after contracting x.
Compare this with running it after contracting both x and b, allowing
dependent contractions. Every winner of the latter scan wins in the
former by diminishing returns. The counts differ by at most one since
the ranks are r(L+x)−r(x) and r(L+x+b)−r(x+b). Moreover every winner
of the latter scan was a winner before the pivot, because its original
greedy test conditioned on at most both endpoints and the cheaper
tail. This works whichever endpoint was covered.

Consequently a prediction correct in the next problem can become a
false positive on passing back through this step at most once on the
tail. There are at most c steps touching the cover, since pairs are
disjoint. The initial c and the two charges per such step give 3c.
If the final minor has a unique basis its rows meet all remaining
reference constraints and incur no additional errors.

## A sufficient condition for the general problem

On every input of two supplied bases of size q, find a plan of length
l in expected O(q) comparisons with

    E[l − 288c] ≥ δq

for an absolute δ > 0. Then [noisy prediction](../certificates/NOISY.md) gives an
exact Las Vegas linear comparison algorithm for arbitrary matroids.
This leaves open how to find good plans cheaply. The reference
basis must be free to depend on comparisons. [Even uniform blocks
can force sorting](../prediction/PIVOT_COST.md) if we commit too early.

One can even offer a menu of L plans of length at least δq each.
It suffices that the best cover has expected size O(n/log n) and
ln L = O(n/log² n), n = 2q, with expected linear cost to construct
the menu. Sort one fresh p-sample and choose the plan with smallest
sample-induced cover. The [shared cover calculation](IMPROVING_CUTS.md)
gives expected cover at most 2(p E c_best ln 2 + ln L)/p². It applies
also to nonbipartite violation graphs with a factor two on this
bound, since endpoints of a maximal matching form a cover, so a
matching of size at least c/2 exists. Taking p = min(1,K/log n)
for large enough fixed K gives the required score for large n.
Solve the finitely many smaller sizes by sorting.

For a distinction from repairing the two internal orders, take binary
rows e₁,…,e_q and outsiders x₁=e₁, xᵢ=eᵢ+eᵢ₋₁ for i > 1. Pivot
(eᵢ,xᵢ) in index order. In the current quotient the only reciprocal
requirements are xᵢ < xᵢ₊₁. With even q put the second half of the
outsiders before the first, each half internally increasing. Just
one test fails, although at least q/2 outsider labels would have
to move to restore the required order. The prediction guarantee
holds irrespective of the row order and interleaving.

[PivotPlan.lean](../../LinearMatroid/PivotPlan.lean) proves the prefix
rank calculation for separation, the one-new-winner bound from
greedy tests, and the error accounting. The reduction to these
hypotheses and the menu argument are written proofs.
[scripts/check_pivot_plan.py](../../scripts/check_pivot_plan.py) tests every prefix of
mixed plans against exact greedy and minimum vertex covers on
103,800 small binary cases and 1,000 Vámos cases.
