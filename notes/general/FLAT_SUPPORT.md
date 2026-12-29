# Charge flat searches to distinct winners

For q nonempty set minima on n keys let d be the number of distinct
keys returned. With a strict order and free unweighted computation,
deterministic exact search costs

    O(n + d log₂(2 + log₂(d+1)) + d log₂(1 + q/d))                (1)

comparisons on that order. We can omit singleton queries before
defining q and d. Zero queries require no comparisons. In particular,
even with n queries we get linear comparisons whenever d = O(n/log log n).
Neither d nor the winning keys are supplied. A common cheapest key
in every set gives d = 1, even for an incidence graph with a large
induced matching after removing that key.

The same bound holds for an arbitrary batch of matroids on subsets
of the same keys, with q the sum of ranks and d the size of the union
of the minimum bases. The last section gives a balanced-rank application
where the original sum of ranks may be arbitrarily large.

## The support theorem

Take a known normalised monotone real submodular function f. On the
unknown cheap-first order let g be its vector of greedy increments.
Give the possible vectors any public binary prefix code with full
support. Let h be the length for the true answer and d the number
of strictly positive coordinates. Then there is a deterministic
comparison tree recovering g in

    O(n + h + d log₂(2 + log₂(d+1)))                            (2)

comparisons. Real values here require only the finite tables of
structural equalities and answers. No arithmetic on the unknown weights
is used. For a nonmonotone function, subtract its constant and the
modular function with coefficients f(E)−f(E−x) at x. Diminishing
returns gives monotonicity. Then d counts increments strictly above
their last possible marginal. Reversing the order and using
f(E−S)−f(E) instead counts increments strictly below their first
possible marginal after the same normalisation. One can interleave
the two solvers and stop at the first answer.

The change to [flat splitting](FLAT_SPLIT.md) is small but important.
Total value may now be enormous even on one label. Stop at small
**cardinality** and carry one distribution on answers through the
entire search. There is no need to know a terminal's support before
solving it.

### One call

Remove zero singletons. Write L = ceil(log₂(2n+1)) for the fixed
root cutoff and ℓ = ceil(log₂(L+1)), taking n positive. On m labels
build the [forecast chain](GAP_FORECAST.md#2-a-message-chosen-after-the-chain-is-built)
with b = 128. Let U consist of the labels in open gap components
of size greater than L. Use the chain singletons and open gaps as
ordered buckets. The date t(x) is the first bucket prefix spanning x,
where spanning means zero marginal. Positive keys have date equal to
their own bucket b(x). Every date prefix is the closure of the
corresponding bucket prefix and is tight for g.

Run the [stopped search](FLAT_SPLIT.md#3-read-a-stopped-path-using-comparisons-to-later-keys)
on dates, splitting additive components before each decision.
Stop each component of size at most L, or at full depth. The proof
of locality uses only diminishing returns, monotonicity and additivity.
The graph on the slice between tight sets is induced from the graph
of g, and the local increments are g restricted to it. In particular
every nonempty terminal contains a positive key. Indeed an element
in a date interval was unspanned just before the interval, so has
positive singleton value in the slice. The component then has positive
total value. The split search's minimum lower endpoint rule and
last-probe discount apply verbatim since the new stopping condition
is public once we have the component.

If there are i initial components and j terminals, put z = j−i.
**Given g**, the stopped paths have a prefix code of length at most

    7m + ℓ z.

Use the [marked forest](FLAT_SPLIT.md#2-the-stopped-paths-have-a-short-code).
Directed degrees use at most 4m bits, marks at most m, marked depths
ℓ z. A seed at each executed split component costs at most m bits
in total since at every one of L depths these components have size
greater than L. Pad the fixed fields. Marks determine the number
of depth fields. There is no unary encoding of g in this message.

Solve terminals of size p ≤ L by the [irreversible scan](../batches/HEAVY_EXTREMA.md#a-general-scan-lemma).
Accept exactly on positive marginal. A skipped key has zero marginal
over all supersets, so skipping preserves every later increment.
Encode the keys accepted and their absolute positions with two p-bit
masks, then their permutation by local indices using ℓ bits each.
The masks fix the remaining length. For e accepted keys the scan
costs O(p + ℓ e), including learning their order. Replay it to get g.

In a larger terminal at full depth test each label for b(x) = t(x).
Delete later arrivals. These have zero increment. The earlier dates
and earlier buckets have the same closure, so this leaves the ordinary
bucket problem without loops, as in [flat splitting §4](FLAT_SPLIT.md#4-finishing-and-paying-across-calls).
Separate components again. Solve small ones by the same scan. Enqueue
the rest. Their total size r is at most |U|. No extra comparisons are
needed to identify components.

### Two budgets that persist across calls

First count the positive keys still pending minus the number of
pending components. This nonnegative reserve starts at most d.
Every terminal either gives at least one continued component or
spends at least one positive key on final scans. Hence replacing
i components with the new queue entries decreases the reserve by
at least j−i. Thus Σ z ≤ d on **every finite prefix** of the run.
The total number of positive keys in final scans is also at most d.
The algorithm never has to measure the reserve.

Second keep the [shared population](GAP_FORECAST.md#5-pay-for-the-answer-only-once)
of root answers, starting with masses 2^(−h) for their respective
lengths. Sum branch weights back into the parent records after each
phase, retaining updates across siblings. At each call use the
restriction of each proposed vector, discarding impossible proposals.
The true vector always restricts correctly. Write c for the ceiling
log₂ ratio of total mass to true mass. Initially c ≤ h.

* Branch uniformly over the 16m-bit chain tapes. Total mass grows
  by at most 2^m. The retrospective tape earns at least 128r bits.
* Branch by the conditional stopped path code, using mass fractions
  2^(−length). Every probe leaves at most 7/8 of total mass. Six
  probes therefore halve it. The true path loses at most one extra
  bit per label beyond its description.

For u probes in the call this gives

    c' + 128r + floor(u/6) ≤ c + 25m + ℓ z.

Indeed the true branch pays 16m + 7m + ℓ z + m and population growth
costs m. If q₀ is pending size it changes by r−m. The potential
c + 128q₀ plus ℓ times the reserve drops by at least 103m + floor(u/6).
This proves termination even for r = m. Including the scan charge,
we obtain

    Σ m + Σ u + ℓ Σ e ≤ 6(h + 128n + 2ℓ d).

The chain and terminal work outside probes and scan charges costs
O(Σ m). This proves (2), replacing log log n by log log d in the
support term by separating d ≤ √n from d > √n.

## Decode all rows

Use the sum of the rank functions. Its increments are the per-key
winning counts. These determine every row's basis since any tuple
with those counts ties the sum of true positions of the unique row
optima, and no row can improve. See [joint forest](../batches/JOINT_FOREST.md#why-just-the-counts-suffice).
Send the support mask, then the index of the composition of q into
d positive counts on that support. There are binom(q−1,d−1) choices
for d > 0, at most (eq/d)^d. This proves (1). For set minima the
rows have rank one. Publicly reversing the order gives maxima.

## Trim both sides of a reference basis

For each row choose any public basis B. Write X for its complement
in that row and D = r(X). This is exactly the greatest number of
exchanges from B to another basis, since a basis of X extends to
a full basis. The dual rank of B is also D.

1. Solve the restriction to X and keep its winners A. Every other
   element of X loses globally since its cheaper witnesses remain.
2. Solve the dual restriction to B in reverse order and keep its
   dual winners H. Every element of B−H wins globally by the same
   argument in the dual.
3. Contract B−H, delete X−A and solve on H ∪ A. The original optimum
   is feasible under these fixings, so the lift is exact.

Batch each step across the rows. Each batch has sum of ranks
Q = Σ D, including the last since we contract |B|−D independent
elements in each row and retain a basis. If a is the number of
distinct labels appearing in any A or H, (1) applies to all three
batches with d replaced by a and q by Q, since the bound is increasing
in d. This can be useful even for repeated balanced rows. For one
matroid the bound is O(n + D log₂(2+log₂(D+1))), since a = 2D.
For example, take independent sets of size at most r on two r-element
parts with at most D from the second. The first part is a reference
basis of eccentricity D even though both rank and corank equal r.
The reduction does not address all balanced matroids.

## Checks

[Lean](../../LinearMatroid/FlatSupport.lean) verifies the six-probe
inequality, the mass-to-credit conversion, the support reserve and
the combined queue budget. The recursive algorithm, codes and batch
corollaries are written proofs. [Finite tests](../../scripts/check_flat_support.py)
exercise 100,416 calls over every four-key matroid and every triple
of distinct nonempty subsets with coverage weights 1, 1000 and
1000000, all orders and consecutive bucketings. They check support,
late deletion and the reserve, plus 4,032 reference-basis trims.
They do not implement the chain or weighted population.
