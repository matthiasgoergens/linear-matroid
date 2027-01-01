# Cap the error in the counts, not in the assignments

[Stable partners](../projections/STABLE_PARTNERS.md) learns one pairing for all interleavings when mean complementary overlap is small.

The [cut pool](../projections/POOL_CUTS.md) problem has an exact
solution for low overlap. A cut can have just one duplicate and
almost every old label assigned to the wrong side. Predict **one
win per label** and leave the assignment unspecified. We can even
do this for many entire partitions at once.

## The comparison bound

There are n distinct keys in an unknown strict order. A request
is a matroid on any number of tagged occurrences of these keys,
with a public tie order. It can be a direct sum of many problems.
Predict a feasible count vector y of how many times each key wins.
Write x for the true counts and k = ‖x−y‖₁/2. This is an integer
because both vectors sum to the rank.

* Recover every canonical minimum basis in expected
  O(n log₂(2 + Σ kᵢ²/n)) comparisons.
* Alternatively give each request an integer cap tᵢ ≥ 0. Return the
  entire basis for kᵢ ≤ tᵢ and flag **every** overflow, in expected
  O(n log₂(2 + Σ (1+tᵢ)²/n)) comparisons.

Neither bound charges the number of occurrences. All structural
search is free. Arbitrary integer forecasts with full L1 error
instead of half work too. Choose a nearest feasible forecast for
free, apply the triangle inequality and check the original threshold
on each returned answer. The first bound complements the
[total count error](../repair/COUNT_REPAIR.md) results, which can
be better when a few requests dominate.

## Application to two disjoint bases

Use the [notation of cut pools](../projections/POOL_CUTS.md).
Each request proposes a whole partition of C. In a single direct
sum put all the old projections on B obtained by contracting C − A
for the various blocks A. The all-ones prediction is feasible by
[the assignment lemma](../projections/PREFIX_BLOCKS.md). Then

    k = Σ_b max(0,x_b−1) = q − |⋃ W(A)|.

Thus a linear menu of arbitrary partitions can each be tested for
any constant overlap budget, with complete answers for all passing
partitions, in expected linear comparisons. For two sides alone,
[ordinary capped correction](CAPPED_BATCH.md) already suffices
on two symmetric copies of each label. Unbounded block counts are
where the grouped proof below matters.

For each recovered partition solve locally on A ∪ W(A) after
contracting C − A. More precisely, we can choose **one** partition
after seeing all reports and pay the local solve costs only for it.
The local inputs total 2q. The answers certify at least q−k global
winners by the pool argument. Alternatively select |A| cheapest in
each input and pay the additional measured rank deficiencies there.
A partition into singletons can have k = q−1, and one giant block
has k = 0 but leaves the original problem. We still need partitions
offering both cheap local work and small overlap.

## Replace each request by symmetric copies

Use the [symmetric copy construction](../repair/COUNT_REPAIR.md).
For clarity let f(S) be the rank of all occurrences with key in S.
On the same number of interchangeable copies per key use rank

    r(Y) = min_S ( f(S) + |Y outside the keys S| ).

This agrees with f on unions of whole keys. Hence greedy wins the
first x_j copies at key j. The first y_j copies give a reference
basis by feasibility and its miss count is k. Actual occurrence
identities follow from x alone. Among original bases with those
counts minimise the sum of public tie indices. Giving every key
its true position times a sufficiently large constant plus its
tie index proves uniqueness, since the position term is fixed
and the true greedy optimum has distinct refined costs.

Make two virtual keys per key globally, reference first and outsider
second, with all copies of each virtual key consecutive. This order
works in every request regardless of y. Each virtual comparison
costs at most one original comparison. Coins are independent per
virtual key and shared across requests. Reversing the order for
duality reverses the within-group order too.

## Uncapped grouped correction

Follow [batch correction](BATCH_CORRECTION.md) with one fair coin per
virtual key. Contract omitted reference groups, delete omitted outsider
groups and recurse once. Restore reference groups first in reversed
duality and then outsider groups in the primal. In either orientation
the source basis spans the target. The number of winning outsiders
in any intermediate problem is at most k. Releasing reference
members preserves outsider wins, and adding outsiders preserves
reference losses.

In one restoration retain the source basis and, for each missing
group, only the occurrences winning when it alone returns. This is
the [occurrence filter](OCCURRENCE_FILTER.md#2-how-a-label-uses-the-lemma).
At each restoring key sum the filter's monotone submodular functions
across requests. A spanning subset for the sum spans every term.
The [spanning batch](SPAN_BATCH.md) therefore does all filters with
parameter at most the sum of the retained extra occurrence counts ℓᵢ.
Always-present groups are allowed as columns of the source basis.
The full answer survives since other returning groups can only
suppress wins. The retained problem has corank ℓᵢ. On its reversed
dual use the [ordered positive jumps](SPAN_BATCH.md#a-tool-for-small-budgets)
of rank on groups, with squared bill Σ ℓᵢ². Scan the positive
groups in that order to recover occurrence identities. Groups of
zero gain can be omitted without changing any later closure.

Here is the second moment needed for this step. Fix the opposite
side's sample. In working order admit the always-present groups.
At each sampled-side group compute its rank gain w over the admitted
prefix **before** seeing the coin. Admit the group on heads. The
head mass is at most k on every tape. The tail mass is exactly ℓ.
For remaining head budget r the total future mass Z satisfies

    E Z ≤ 2r,    E Z² ≤ 6r².

Induct on remaining coins. Since heads is possible, w ≤ r. The
children have budgets r−w and r. Adding w before taking the second
moment gives at most

    w² + 2w(2r−w) + 3((r−w)²+r²) = 6r² − 2w(r−w).

The first moment is immediate by averaging. This argument permits
adaptive weights. With m active virtual keys, concavity thus bounds
each restoration by O(m log₂(2 + Σ kᵢ²/m)) in expectation. The
sampled errors never increase. At depth j the expected number of
keys is at most 2n/2ʲ, so summing these bounds costs the claimed
amount. Empty or single-key calls require no comparisons.

## Caps with very large groups

For one request write b = t+1. Contract all but the last b copies
in each oversized reference group and delete all but the first b
in each oversized outsider group. Add the contracted copies back
on a successful return.

This preserves min(k,b). Freeze one copy at a time. Contracting a
winner or deleting a loser is exact. If the earliest remaining
reference copy loses, at least b later copies also lose by symmetry
and their losses persist under contraction. If the last outsider
wins, at least b earlier copies win and persist under deletion.
Once the error is below b all freezes are therefore exact.
Symmetry within the surviving groups persists in minors.

Now use the recursion of [capped correction](CAPPED_BATCH.md),
sampling whole virtual keys. Propagate overflow from the child.
Run fresh uncapped grouped correction on the current requests
whose child passed, then check their caps. The point of trimming
is to control false negatives in the sample.

For independent fair coins of fixed weights w ≤ b with sum z,
let Y be the sampled weight. Then

    z² Pr[Y < z/4] ≤ 48 b².

Indeed 2Y−z is a signed sum with fourth moment at most
3(Σ w²)² ≤ 3b²z² by expansion. Apply Markov at z/2.

First sample reference groups, contracting the omissions. Count
the sampled original losing copies. They still lose. Thus the
intermediate number R of winning outsiders is at least a fair
weighted sample of mass k. Conditional on that mask, sampling the
outsider groups retains at least a fair weighted sample of mass R
as winners. Both applications have weights at most b. For k ≥ 16b
the child can pass only if R < k/4 or, with R ≥ k/4, the second
sample has mass below R/4. Hence

    k² Pr[child passes] ≤ 48 b² + 16·48 b².

Smaller k costs at most 256 b² outright. This gives the required
squared bill at every return. Sum over shrinking key counts as
before. Independence between different requests is unnecessary.

[Lean](../../LinearMatroid/CountCaps.lean) proves the adaptive
two-moment estimate, the signed fourth moment and the lower tail
on finite tapes. The reduction, filter and recursion are written
proofs.
