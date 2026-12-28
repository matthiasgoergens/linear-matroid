# Changing the relaxation during median repair

A long chain of missing flats need not be expensive. The algorithm below
pays for **changes of solver** along the actual weight order. The choice
of solver may depend on the entire set of labels in the prefix. Only
unweighted computation is free. Break ties by label and minimise.

## A rule on sets, applied without sorting

Fix a rule assigning a name to each nonempty subset P of E. Each name
specifies a matroid relaxation N of M with linear-comparison solvers on
its minors, with a uniform constant. We require just

    r_N(P) = r_M(P)    for the name assigned to P.

There is no limit on the number of names. The algorithm only queries
the rule on sets it has learned. In the hidden sorted order write down
the names assigned to the n successive nonempty prefixes. Let s count
adjacent changes and m₁,…,mₛ₊₁ be the lengths of the constant runs.

**Theorem.** Exact optimisation takes

    O(n + ∑ mᵢ log₂(n/mᵢ)) ⊆ O(n log(s+2))

comparisons. This holds deterministically for deterministic solvers,
and in expectation for Las Vegas solvers with the stated cost on each
input. The sequence of names is only used in the analysis.

For example assign a laminar quota family containing the cyclic core
of the closure of P. Use actual ranks as upper quotas. As in the
[anchor calculation](../heaps/ANCHOR_CHAIN.md), that one quota forces equality
at P. One can preassign a family to each cyclic flat. Any assignment
using at most k runs along each inclusion chain gives O(n log(k+1))
comparisons, regardless of the height of the lattice. A sufficient
condition is k ordered layers, each laminar, with layer numbers
nondecreasing under inclusion. The cores are nested since they are
unions of all circuits in nested closures. Merely covering the flats
by k families does not prove a k-run bound.

## Local solve

In a call on an interval T let K consist of all cheaper labels. Keep all
labels, including loops. Find the cheapest x of T by one scan. Consult
the rule on K ∪ {x}. Choose any M-basis B of K without comparisons.
Use the named solver on (N/B)|T and keep the cheapest r_M(K ∪ T) − r_M(K)
of its winners by linear selection. This computes the greedy basis H of
the truncated relaxation. It includes every independent set of (M/K)|T
in its feasible family since adjoining B preserves independence there
in M and hence in N.

If H is independent in M/K, return it. Otherwise split T into halves by
median selection, recurse on the cheaper half and on the dearer half
after contracting the cheaper one, and unite the results. This is the
ordinary greedy split. Empty intervals need no solve.

**Why a constant run terminates.** For any local prefix Q where the
chosen name agrees in rank on P = K ∪ Q,

    r_M(P) − r_M(K) ≤ |H ∩ Q|
        ≤ r_N(B ∪ Q) − |B| ≤ r_N(P) − r_M(K) = r_M(P) − r_M(K).

The first inequality uses relaxation and greedy prefix dominance.
If the name stays constant, equality throughout gives exactly the true
greedy decisions by consecutive differences. Thus failure implies an
internal name change. A successful solve is exact even if names changed,
by independence and dominance.

In the laminar case one can instead put quota r_M(K ∪ (F ∩ T)) − r_M(K)
on F ∩ T for each named set F, with the same root cap. If F witnesses
r_M(P) = r_M(F) + |P − F|, its local quota suffices because
r_M(K ∪ (F ∩ T)) ≤ r_M(F) + |K − F|. This is the implementation in
the checker.

## Charging by run length

Each call costs linear comparisons in its size. At depth d a run of
length m intersects at most two failed intervals that contain any of
its labels, since each must cross an end of the run. Charge that run
at most min(m, 2 ceil(n/2^d)) labels at that depth. For the first
ceil(log₂(n/m)) levels use m. The remaining sum is O(m) by geometric
decay, since singletons never fail. Add n for the root. All children,
successful or otherwise, have total size equal to the sum of failed
sizes. Concavity gives the claimed bound in terms of s.

[Lean](../../LinearMatroid/RunRepair.lean) verifies the logarithmic bound
on failed sizes for median traces with a different name somewhere in
each failed interval. It derives disjoint switch budgets for the two
children and uses [SplitCharge](../../LinearMatroid/SplitCharge.lean).
It also checks the one-disagreement charge for each missed winner.
The entropy refinement and application to ranks are written proofs.
[The test](../../scripts/check_run_repair.py) uses a greedy chain cover on small
binary instances and all orders on the Vámos matroid. It checks each
failure and the final basis using sorted reference scans.

## A noisy version for the general question

Even when the name changes, every prefix where the chosen solver has
rank equality has the right count. A wrong label needs an incorrect
count on at least one adjacent prefix. Consequently the number of
wrong labels is at most twice the number of rank disagreements, and
the number of missed winners is at most the number of disagreements
since the sizes match.

Partition the order into a fixed number of equal-sized intervals by
multiselection. In each interval pick a uniform random position and use
its prefix's name for the whole interval. This only needs one more
linear selection per interval. Return the union of the local answers,
even when dependent. If name frequencies within an interval of size m
are pᵢ, the expected missed winners there are at most

    m (1 − ∑ pᵢ²).

The actual bound replaces differing names by strict rank disagreements,
so even high name diversity can be harmless. A total expected bound of
n/96 on every input of rank at most n/2 would give exact expected linear
comparisons by [constant-error prediction](PREDICT.md). One can also
spend linear comparisons learning the rule before the pilot draws.
We have no universal construction giving this bound. Naming the single
quota P itself is always possible and can change at every step.
