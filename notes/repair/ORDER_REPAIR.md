# Using a solver with an unreliable order promise

[Pretending the separator is sorted](../packets/VIRTUAL_SPLIT.md) gives
ordinary smaller problems with no new comparisons. Each discarded
label or hidden order exception costs at most one missed winner.

[Random greedy covers](../certificates/PIVOT_COVER.md) remove the transversal solve
and improve the sufficient expected deletion tolerance to n/48.

**Update.** [Ordered buckets](../entropy/BUCKET_ADVICE.md) allow exp(O(n))
proposals and arbitrary exceptional labels for that family of promises.

Fix an n-element matroid and its actual strict weight order. Suppose
we have a strict partial order P and an algorithm that finds the
minimum basis for **every linear extension of P** in expected O(n)
comparisons. The actual order may violate P. Let h be the fewest
labels whose removal makes the remaining order agree with P.

* On this instance we can find the exact optimum in expected
  O(n + h log n (1 + log log n)) comparisons for n ≥ 2.
  We need neither h nor the exceptional labels.
* For the universal conjecture it suffices to prepare such a P
  with E h ≤ n/(96 · 1025) on every matroid of rank at most n/2
  in expected O(n) comparisons. The promise solver may be specific
  to the original matroid and P. No promise on its minors is needed.
* Alternatively we can prepare a list of such promises containing
  one true promise, with log list size O(n/log n). The choice of
  promise may encode which algorithm to use.

All comparison constants must be uniform. Structural computation is free.
Use distinct labels to break ties. If the solver relies on preliminary
comparison results, include them in P and take the transitive closure.
A solver relying on additional information about the actual order
would need a separate argument.

## Find exceptional labels

Form one row and one key per label. Row x has threshold x and
neighbours all y with x P y. The valid edges of
[threshold cover](../certificates/THRESHOLD_COVER.md) are the inversions x P y
where y is actually cheaper than x. Write ν for their maximum
bipartite matching size.

**ν ≤ h.** The two copies of the same label might both occur in
the matching. Identify them. The matched edges become disjoint
directed paths since indegrees and outdegrees are at most one and
P is acyclic. Inversions are transitive, so at most one vertex on
each path can survive. This charges every edge to a different deletion.

Run threshold cover with sampling rate p and take H to be the union
of its reported rows and selected real keys, identifying copies. Then

    H hits every inversion,     E |H| ≤ (1 + 1/p) ν ≤ (1 + 1/p) h.

## Simulate a legal comparison oracle

For each x find the latest actual label in

    ({x} ∪ {z : z P x}) − H.

Call it a(x), using a shared bottom sentinel for the empty set.
One batch of [set maxima](../../THEORY.md#verification-and-sampling)
costs expected O(n) comparisons. Fix any topological order t of P.

Run the promise solver, comparing x and y lexicographically by
(a(x),t(x)) and (a(y),t(y)). Each query costs at most one actual
comparison. We never sort the anchors.

* If x P y the first downset is contained in the second, so the
  anchors are nondecreasing. The tie breaker respects P.
* For x outside H, every surviving strict predecessor is cheaper
  than x. Thus a(x) = x and the simulated order agrees with the
  actual order off H.

For example, if a P b P c and the actual order is b,a,c, taking
H = {b} gives anchors a,a,c. The simulator places b immediately
after a in this example. Using just the generating edges would be
unsafe. With actual order c,b,a, removing b hits both generating
edges but leaves the inversion a P c.

By [inversion matching](../exchanges/INVERSION_MATCH.md), the true winners missed
by the simulated optimum pair bijectively with the extra winners
along comparisons reversed by the simulation. Each pair hits H.
Hence the simulated basis misses at most |H| true winners.

## Paying for both solves

For the single-instance bound set p = 1. The private keys predict a
basis for the transversal solve. Its optimum uses at most ν real keys
since their assignments form a matching of inversions. Use
[basis repair](SQUARE_REPAIR.md) on that prediction, then again on the
simulated basis of the original matroid, which misses at most 2h.
This gives the first bound.

For the universal reduction set p = 1/1024. The simulation supplies
a prediction with at most n/96 expected misses. The three children
of [prediction repair](PREDICT.md) have expected total size at most
31n/32. To pay for the sampled transversal solve use ten levels of
[nested half sampling](../projections/RELEASE_OVERLAP.md#paying-for-the-exact-projection).
The bottom sample has expected size at most 2pn. At each returning
level the survivor solve has expected size at most twice the expected
sampled transversal rank, hence at most 2pn. All filters together cost
expected O(n) by geometric summation. Total expected child size is at most

    (31/32 + 22/1024)n = (1014/1024)n.

As usual, define the recursion tree using mathematical optima and fresh
coins at each call. Conditional expected size decays geometrically.
Almost surely the tree is finite, and induction gives exactness.
The simulation uses fresh solver coins conditional on its virtual order.

## Choosing among promises

Suppose a list of L possible partial orders contains one respected
by the input. Condition on its preparation. Write b = ln L. Sample
each label independently at rate s and sort the sample. For every
candidate P and target y take the latest sampled strict P-predecessor
as threshold, defaulting to bottom. All thresholds can now be ordered
for free. Let v(P) count targets cheaper than their thresholds.

Apply the [live list procedure](../prediction/THRESHOLD_LIST.md#spending-comparisons)
with uniform initial weights, T rounds and mass cutoff τ. A true
promise never fails. The output Q therefore satisfies

    E v(Q) ≤ nτ + nb/T,
    E comparisons ≤ sn ceil(log₂ n) + T + b/τ.

For each fixed P take a maximum bipartite matching of inversions.
Every sampled left endpoint forces a different right endpoint to
violate. The left endpoints are distinct, even if some also occur
on the right. Thus

    E exp(sν(P)/2 − v(P)) ≤ [exp(s/2)(1−s+s/e)]^ν(P) ≤ 1.

Bound the exponential for the adaptively selected Q by the sum over
all L candidates and apply Jensen. This yields

    E ν(Q) ≤ (2/s) [nτ + (1+n/T)b].

The cover and simulation only need this bound on ν. For
ℓ = ceil(log₂ n), b ≤ Cn/ℓ, take T = n, τ = 1/ℓ and s = K/ℓ
with K ≥ 2 · 96 · 1025 · (1+2C). Sort outright when ℓ < K.
This meets the universal prediction budget in expected linear
comparisons. The constants here are large.

A list of candidate bases is a special case. Promise that every
basis element precedes each outsider that can replace it. The
promise solver then returns that basis without queries. More
generally a single promise can admit exponentially many different
optima, for instance by leaving independent pairs unordered.
The open step is to construct useful lists with cheap solvers for
arbitrary matroids. Taking the empty promise would assume the goal.

## Formal scope

[OrderRepair.lean](../../LinearMatroid/OrderRepair.lean) proves the matching
charge by splitting at the upward closure of the survivors, the
virtual order construction given maxima and a topological order,
the cardinality bound for missed winners, and the budget arithmetic.
The sampling analysis, algorithm composition and list guarantee
above are mathematical proofs. The file contains no executable
promise solver.

[Selecting a promise](../lower-bounds/RARE_INSERTION.md) permits
exp(O(n)) partial orders with bounded induced matching number,
including interval orders, and allows errors in the best proposal.
