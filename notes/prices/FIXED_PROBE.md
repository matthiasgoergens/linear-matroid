# Deterministic probes with a fixed stake

[Signed median search](SIGNED_MEDIAN.md) used a prior and minimax.
We can remove both, allow incorrect forecasts and give a worst-case
bound on **every** history. The same discount for settling requests
also gives a deterministic version of the sparse
[posterior row theorem](../exchanges/POSTERIOR_ROWS.md).

## Deadlines, even with incorrect advice

A signed row asks for a lower bound on the target's slot in a known
sorted chain. Test j means that at least j entries precede the target.
Reverse both orders to handle upper bounds. A plan gives one index
or abstains. Give the row an integer budget b of reward bits. All
plans commit before its probes. Rows, plans and b can depend on the
public transcript. Let B bound the sum of budgets, counting the two
directions separately.

A plan may be a causal decoder paying one bit per binary branch.
Initially there is one decoder. Use a prefix code for any initial
menu. A path of cost C receives fraction 2⁻ᶜ of initial mass before
the effects of probes. Take finite menus and horizons throughout.

**Theorem.** With at most 5B+1 comparisons, simultaneously for every
path, the sum of b over its requests still undecided at their respective
deadlines is at most C plus the number of its false requests. In fact
we pay only for false requests explicitly refuted in the search.
An undecided request counts even if its predicted direction is wrong.

Start with total mass 2B+1. Split in half per decoder bit. Search
each row in b stages, retaining all its unsettled requests between
stages. At each stage do the following.

1. Find the greatest requested j whose inclusive upper tail of
   unsettled requests has mass at least **two**. Use the always true
   sentinel zero if there is no such j.
2. On no, halve the records in that inclusive tail. Retire those
   requests for this row only and retry the stage.
3. On yes, retire requests through j. Double all unsettled records
   strictly above j and finish the stage.

False requests are penalised at most once each. Every request still
undecided at deadline received b doublings. Every retry costs at
least one unit of mass, every completed stage adds less than two.
Thus there are at most 4B+1 retries. Total mass stays strictly below
twice its initial value. A path with M missed bits and f penalties
has at least its initial share times 2^(M−f). Thus M−f−C < 1,
as required. A common denominator makes all computations integral.

For the [future tree](../general/FUTURE_TREES.md) insertion search,
test exact target gap against pivot gap by trichotomy, using at most
two comparisons. On equality insert and end both searches. For a
lower bound D on actual gap A, the other outcomes are A < j (retry)
and A > j (finish stage). Use a formal pivot −1 below gap zero.
A truthful request either gives insertion, proves A > j ≥ D or earns
the full b bits. Reverse for upper bounds. Silence unresolved records
on that label in the second search as in the
[signed traversal](SIGNED_MEDIAN.md#both-searches-in-the-matroid-traversal).
This replaces the probabilistic probe step even when the realised
description cost is unknown. It still charges the split and flip
descriptions. The general comparison rate has not improved.

## Sparse requests with private prices

Use the [posterior row setup](../exchanges/POSTERIOR_ROWS.md#comparison-theorem).
Order q chooses one of at most 2^h records. Each record demands
true signed tests on at most m rows. Let G(q) be its greedy basis
and D(p,q) the number of winners of p missing on q. For fixed
integer k ≥ 1 the following takes at most **4k(h+m)** deterministic
comparisons. In the resulting leaf, for every compatible p put

    R(p) = min (d + Σᵢ cᵢ/k)

over nonnegative prices satisfying, for every compatible q,

    D(p,q) ≤ d + Σᵢ cᵢ [q's request in row i is false on p].

The prices and slack may depend on the leaf and on p. There is one
public distribution on compatible bases with expected distance at
most R(p) from G(p) for **every** p. Moreover any two compatible
answers are within R(p)+R(q). Return the answer of a compatible
order minimising R to obtain a deterministic error at most 2R(p)
on each p. The distribution itself gives R(p) with random output
and deterministic comparisons.

Give each record one unit. Discard records with no compatible order.
While some row has unconfirmed requests of weight above 1/k of
total weight, test a weighted median of those indices. On yes halve
the weights of all newly confirmed records for this row. On no
discard all records with requests at or above the pivot. Each step
loses at least 1/(4k) of total weight by the inclusive median property.
Every surviving record has weight at least 2⁻ᵐ. This proves the depth
bound since each 4k steps at least halve total weight.

Normalise the remaining weights, choosing one compatible representative
order per record. A request false on p cannot have been confirmed.
Average the price inequality against these representatives to get
the simultaneous radius guarantee. The diameter bound follows by
the triangle inequality. Record weights can also start at 2⁻ᶜ
for individual code lengths C of Kraft sum at most one. The depth
is then at most 4k(C+s) for **each** surviving record with s charged
confirmations. Only charges actually incurred matter.

When even naming the active rows is expensive, use
[private masks](../exchanges/MASKED_ROWS.md) instead.

## Checks

[Lean](../../LinearMatroid/FixedProbe.lean) proves the deadline
accounting and path bound, median discount, sparse depth and
integer-scaled averaging bound. The comparison strategies and their
applications are written proofs. [Small checks](../../scripts/check_fixed_probe.py)
exercise the deadline algorithm on 11,664 inputs including false
forecasts, using integer weights.
