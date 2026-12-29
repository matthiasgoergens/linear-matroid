# New winners pay for releasing the rows

[Iterating count repair](PRICE_ROUNDS.md) gives exact expected
O(n + k H log₂²(2H)) comparisons and a separate bound of n H^(1+o(1))
for k ≤ n H^c with any fixed c ≥ 0, H = 1 + log* n.

[Closing components on keys](../general/KEY_SEAL.md) now gives the ordinary
single-use rate O(n + k H log₂³(2H)) even for repeated keys. It
uses the accounting below with both bottom solves replaced.

There are n distinct weight keys in a strict unknown order. They
may occur arbitrarily many times in a matroid or a batch of matroids.
For each key predict the **number** of its winning occurrences, with
total absolute error k over all keys. Use fixed public occurrence
tie breaks. Put

    H = 1 + log* n,    L = H log₂²(2H),
    b = ⌈log₂(2 + log₂(n+1))⌉,    h = ⌈log₂ b⌉.

**Theorem (written proof).** On every order we can recover all the
canonical bases using expected

    O(n + k L (1+h))

key comparisons. No error bound is supplied. Structural work is
free. The same bound holds for integer submodular greedy increments
with arbitrary integer forecasts. This improves the earlier
[repeated-key repair](COUNT_REPAIR.md) factor b(1+h). For one
ordinary matroid the [single prediction bound](REPAIR_FRONTIER.md)
with [FLOOD](../general/FLOOD.md) already gives O(n + k L log₂(2L)).

In particular any family of simultaneous solves with sum of ranks r
costs O(n + r L (1+h)). One can independently reverse and dualise
rows to count the smaller of rank and corank, **provided they are
batched separately by orientation**. Keep the minimum with the
[one forest](../batches/JOINT_FOREST.md) bound if the errors are large.

The main step is a reduction to ordinary matroid solves on **total
expected occurrence count O(k(1+h))** plus a small bottom problem
and linear overhead in n + k(1+h). More precisely the bottom
problems together cost O(n + k(1+h)), handled by the joint forest.
The factor L only prices the ordinary solves. No running time bound
is intended beyond comparisons.

## 1. A filter with a side always present

Use the [symmetric copy construction](COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies).
It suffices to correct a predicted set of occurrences B with
|B △ G| ≤ k, where G is the canonical optimum. B need not be
independent. The prediction is an initial segment at each key,
so splitting it from the rest makes at most 2n virtual keys, called
rows and outsiders. Each group is contiguous in the strict refined
order. Comparing virtual keys of the same original key is free.
The true counts recover all original answers. The construction also
allows subtracting constants, modular shifts and clipping forecasts.

Consider restoring a side of virtual keys while keeping some other
keys always present. Sample the restored side with fair independent
coins. Given the sampled optimum, keep the individual occurrences
that win when their key alone is added to the sample. For keys
already sampled just keep the sampled winners on this side.
These candidates contain all full winners there. Their expected
number is twice the expected number of sampled winners on that side.
In fact the individual restoration set at each key ignores its coin.

The [occurrence filter](../batches/OCCURRENCE_FILTER.md#2-how-a-label-uses-the-lemma)
applies unchanged. The always present keys appear only as possible
columns of the known source optimum. The number of comparisons is
expected O(N + expected retained count), for N virtual keys. Only
unsampled restored keys require queries and the sum of their gains
bounds the spanning budget. We also use this operation in the reversed
dual, where release from contraction is restoration from deletion.
Reverse the entire order including ties.

## 2. Paying for rank

With at most N virtual keys and rank r an exact solve costs expected

    O(N + (1+h)Lr).                                         (1)

Use h successive fair whole-key restrictions. Solve the bottom
by [joint forest](../batches/JOINT_FOREST.md) on its greedy counts. With u
keys it costs O(ub + r) since the counts can be sent in unary.
Here E u = N/2^h ≤ N/b. At each ascent use Section 1, keeping
all sampled winners too, for expected at most 2r occurrences.
Solve that ordinary restriction by FLOOD. The key counts in the
filters sum in expectation to at most 2N.

Throughout, an ordinary solve on l occurrences costs O(Ll), even
when the number of copies is unbounded. Up to n² occurrences the
iterated log is within an additive constant of the one for n.
Above that size simply sort all original keys for O(l) comparisons.
Thus no tail bound on the random occurrence count is needed.
For N up to n² the rate b in the bottom estimate changes by at
most a constant factor. For larger N sort the original keys at
entry instead. In (2) apply (1) with the outside keys **plus**
one virtual key per surviving core occurrence. This extra linear
term is absorbed by the aggregate core bound. Empty calls are free.

## 3. Releasing an independent set recursively

A problem has a core of s **individual occurrences** and an outside
part with at most N virtual keys. Let d count actual winning outside
occurrences. The core is not required to span. For any integer t ≥ 0
we can solve exactly at expected cost

    O(2^t N + L(s + td) + (1+h)L(s/2^t + d)).                (2)

First solve the restriction to the core by the ordinary algorithm.
Delete every core loser. These labels cannot win when the outside
returns. This leaves an independent core C, without changing the
answer or d. Each remaining core member can be treated as its own
key. The two parts use disjoint virtual keys throughout this argument.

For t positive sample each member of C independently at rate 1/2
to get S. Make the following two calls with parameter t−1.

1. Contract C − S. Use S as core, keeping all outsiders. Let D be
   the winning outsiders found.
2. Return to the parent. Release C − S, using the dual filter
   from Section 1 to find a set R of possible losing core members.
   Contract C − R and **also contract D**. Solve with core R and
   remaining outside keys. Lift the fixed winners.

All first-call winners remain winners on release by predecessor
inclusion. The dual filter fixes only actual winners. Together these
contractions therefore preserve every remaining answer. The outside
winner counts of the two calls are exactly |D| and d−|D|. This
partition is pointwise, even though both calls may see almost all
the outside keys.

In the first call at most |D| sampled core members lose. Its rank
is at least |S| because C is independent. Consequently E|R| ≤ 2d
by the fair filter identity. Its evaluation costs O(N+s+d) in
expectation. Conditional on entry, the sum of the two child core
sizes has expectation at most s/2 + 2d.

At each depth total outside winners remain at most d. If s_i is
expected aggregate core size, then

    s_{i+1} ≤ s_i/2 + 2d,    s_t ≤ s/2^t + 4d,
    Σ_{i<t} s_i ≤ 2s + 4td.

At depth t skip the core scan and apply (1). The sum of leaf ranks
is at most the sum of their core sizes plus d. There are at most
2^i copies of the outside key set at depth i. Summing proves (2).

## 4. Follow one path through nested samples

Prepare h nested fair thinnings of the row keys and independently
of the outsider keys. Depth zero has all keys. At depth j let A_j
and X_j denote the occurrences on the retained rows and outsiders.
As in [square repair](SQUARE_REPAIR.md), let F(A,X) be the answer
after contracting B − A and deleting all outsiders except X. Count
only free winners. Write

    a(A,X) = |F(A,X) ∩ X|,    b(A,X) = |A − F(A,X)|.

Both counts are nondecreasing in both arguments. Releasing rows
preserves old free winners, while restoring outsiders preserves row
losses. For the other two inequalities use rank: restoration cannot
lower rank and release can increase free rank by at most the number
of released rows. At the root a+b ≤ k.

Solve depth h first by joint forest. There are expected at most
2n/2^h keys. Encode deviations from the predicted counts by signs
and unary magnitudes totalling at most k. The expected bottom cost
is O(n+k).

At each ascent j = h−1,...,0 take just this path, completing one
step before the next.

    F(A_{j+1},X_{j+1}) → F(A_j,X_{j+1}) → F(A_j,X_j).

* **Release rows.** In the dual filter all row keys of A_j from
  the first answer. Contract all rows certified to win and all
  old winning outsiders. The remaining rows form the core, of
  expected size at most 2k. Its outside winners number exactly
  the increase in a on this step.
* **Restore outsiders.** Filter the outsider keys of X_j from
  the middle answer. Delete all outsiders certified to lose and
  all old losing rows. Solve in the reversed dual, with remaining
  outsiders as core, again of expected size at most 2k. Its outside
  winners are precisely the new row losses, the increase in b.

In each case apply (2) on the stated residual problem. Filtering
and the persistent fixings act on disjoint sides. The estimates
use the fair coins given the larger sets and the opposite side,
**without conditioning on the sampled optimum**. The true corner
answers are mathematical functions of the samples, so no previous
solver choices bias these estimates. Each new invocation of (2)
uses fresh randomness.

Let d_e be the outside winner count for step e of this path.
The key saving over a separate rank bound on every step is

    2 Σ_e d_e ≤ k

on every sample path. In fact the free rank is |A| + a − b.
On a release of u rows with free rank gain v ≤ u, the increase
of b is d_e + u − v because a increases by d_e. On restoration
with free rank gain v ≥ 0 the increase of a is d_e + v because
b increases by d_e. Thus each step increases a+b by exactly
2d_e plus a nonnegative remainder. Subtract also the initial
a+b for a sharper bound. Thanks to Claude’s audit for the factor
two. [Lean](../../LinearMatroid/CoreRepair.lean) checks the step identities
and telescoping. The [test](../../scripts/check_core_repair.py) checks the exact
remainder on both steps of every ascent.
We do not pay for old winners merely because we see their keys again.

## 5. Summing the bill

At ascent j use t = ⌊j/2⌋ in both applications of (2). Each outside
key count has expectation at most 2n/2^j. The expected core sizes
are at most 2k. Thus

    Σ E[2^t N] = O(n),          Σ E[s/2^t] = O(k),
    Σ E[s] = O(hk),             Σ E[t d_e] ≤ hk/4.

The first two follow by geometric sums. The last uses the pointwise
partition of the bill. Substitution in (2), adding the root filters
of each step and the bottom solve, gives the theorem. All schedules
depend on n alone. In particular no solver needs to recognise that
a proposed count is correct.


## Checks and scope

[CoreRepair.lean](../../LinearMatroid/CoreRepair.lean) checks the
partition of outside winners by the two calls, the rank arithmetic
for sampled core losses, telescoping along a monotone path, both
aggregate core estimates and the geometric schedule. The filtering
and probability arguments and the full composition are written proofs.

[Direct tests](../../scripts/check_core_repair.py) ran 3,000 five-level thinnings
on binary and Vámos matroids with arbitrary predicted sets. They
compared every release with direct greedy and checked the path bill.
There were 36,594 releases, 3,896 partially retained groups and
3,038 dependent core scans. The tests use direct greedy to simulate
the filter and terminal solvers. They do not measure the bound.
