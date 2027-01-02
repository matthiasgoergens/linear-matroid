# Use many exchangeable lists to pay for adaptive minors

[Exchangeable lists](EXCHANGE_VIEWS.md) gave a necessary condition
on hypothetical hard priors. Here is an **algorithmic upper bound**
for arbitrary priors. It uses only forecasts of suborders. In
particular, no posterior needs to be recomputed after a split.

The question is what to do when a linear comparison attempt to
split the matroid fails. On a minor of size s we take about 8n/s
lists instead of two. Each list must predict most of the very same
search. The chance of this under a product law is so small that we
can pay for an arbitrary choice of the minor, even at great depth.

## Result

Fix a matroid on n ≥ 1 labels, a law P on strict orders Π and an
integer d ≥ 1. Count weight comparisons only. Break ties publicly.
Write L(d) for the [general rate](GROUP_REPLAY.md), or use
1+log₂ d with ordinary comparison sorting. There is an everywhere
correct exact solver with expected comparison cost

    O(n L(d) + E_P J).                                           (1)

The solver uses the law but never gets a sample or any side
information. Unweighted computation can be exponential. The
expectation includes fresh sampling in the repair step. Fixing a
good random tape gives a deterministic tree for the prior.

Here is the definition of J on a realised order. For each minor
of size s ≥ 1 in either polarity (reverse priorities in the dual),
set

    k = ceil(8n/s),      a = 64kd.

Consider ordered partitions of that minor into connected slices.
A slice contracts every previous part and restricts to its own part.
Require the parts of size >a to cover at least 55s/64 labels.
Call those parts large. In each large part of size g take the last
floor(g/16) members in the local weight order. Form k disjoint
sets A₁,…,Aₖ by taking one of these members per set per large part.
This is always possible. Write Uᵢ for their induced orders.

For such a tuple evaluate, in bits,

    j = log₂ [ P(U₁,…,Uₖ) / ∏ᵢ P(Uᵢ) ].

Use the **original law with masks held fixed** in all probabilities.
Reversing all the orders makes no difference to the ratio. Minimise
j over the representative choices. Take J to be the maximum of zero
and these minima over all the indicated partitions and minors.
All masks and minors in this definition are for analysis alone.

In particular it suffices for linear comparisons at fixed d that
every eligible collection of suffixes admit a choice with jointly
independent suborders, or even with realised ratio at most 2^O(n).
It suffices to check the condition on the actual expiry partitions
of the trials below. No restriction applies to the law inside any
one list. Pairwise independence alone does not justify multiplying
k probabilities.

Every two lists admit the [cube construction](EXCHANGE_VIEWS.md#1-find-the-cubes).
Their matching is recoverable from a suitable reference basis.
The cube lifts to the original matroid by extending minor bases
with a fixed set, and complementing bases in the dual just switches
the choices. The full tuple uses at most s/(64d) labels.

## 1. A trial on a fixed minor

Choose b ≥ 128, a power of two. Run the deterministic
[forecast chain](../prices/FORECAST_CHAIN.md#from-messages-to-marks)
from scratch in fixed label order with F = 2^b. A label either
inserts at a marked gap or reports a run of unmarked gaps. This
costs ≤ 2bs comparisons. There are fewer than 2F possible reports
at each step, including both types.

Give each subset A of the s labels a copy of its marginal law on
orders U, reversed as necessary. For each U and each binary tape
of 16s bits, create a forecaster of initial weight P(U) for that
fixed A. Total initial weight is 2^(17s). Invalid predictions can
abstain. The tape specifies

* the local optimum and in- and outdegrees of an internal spanning
  forest, recovering the partition by the [degree decoder](GROUP_REPLAY.md#one-visit-of-size-s),
* the pivot mask and a mask of labels to skip,
* the final pivot insertion tree shape and the merge of U with
  those pivots, putting a representative before its pivot copy
  on equality.

For instance use s bits for the optimum, 4s for padded unary
degrees, 2s for masks, 2s+1 for the shape and 2s for the merge.
Pad the rest. From earlier reports the decoder knows each current
pivot's final index by descending the insertion tree at the reported
gap. The merge thus locates the slot of the unique representative
of the current group among current pivots. Predict that slot on
unskipped labels. No future comparison is used. Use arbitrary
abstentions when decoding fails.

Mark slots by accumulating weight until adding the next slot would
exceed the total divided by F, then marking that slot and resetting.
Multiply by F the weights predicting inside the reported unmarked
run on a miss. The total at most doubles each step.

Fix any attainable report transcript t. Let E(t,A) be the set of
orders U for which **some tape** hits at least 3s/4 unmarked
reports along t. For this fixed mask,

    P_A(E(t,A)) ≤ 2^(18s−3bs/4) ≤ 2^(−bs/2).                    (2)

Indeed each such U has a boosted copy and the total final weight
is at most 2^(18s). The same bound holds for every transcript.
This avoids a further probability payment for transcripts popular
with one view. Those would have been a problem in a union bound
over all minors.

## 2. What a failed split forces

Use the [split rule](HIDDEN_TIERS.md#when-to-split) with r=64,
the cap a above and expiry accuracy 1/(128r). All extra preparation
costs O(s) comparisons. Let q be the pivot count.

* If q ≥ s/32 use [chain sandwich](CHAIN_SANDWICH.md) with at most
  s/64 exceptions. Fix at least s/64 labels.
* Otherwise search in both polarities for the largest
  [row score](../certificates/ROW_BLOCKS.md) w−64h with components
  of size at most a. If it reaches s/16, solve those components
  and restore the h suspended columns. Recursively solve a fresh
  1/64 sample of the reversed dual core, filter and recurse on the
  original residual. The expected child sum on each input is at most
  (w+h)/64 + s − (w+h) + 64h ≤ 31s/32.
* Otherwise the trial fails. Double b and restart on this minor.
  Ignore earlier transcripts for the new trial.

In both successful cases at most two children have expected total
size ≤ 63s/64. Use the usual [sample filter](../sampling/SAMPLE_CUT.md)
at expected O(s) comparison cost outside the recursive sample solve.

On failure the hidden expiry groups at the actual optimum give
connected slices in date order. If M labels are in groups of size
≤ a, their rows in the better polarity witness score ≥ M/2−s/128
by dropping exceptional rows and suspending exceptional columns.
Thus M ≤ 9s/64. For **every** allowed representative choice the
corresponding orders satisfy Uᵢ ∈ E(t,Aᵢ) for all i. Indeed the
[slot inequality](EXCHANGE_VIEWS.md#2-one-representative-per-group)
replays every nonpivot no later than its group representative.
The total misses per view are at most

    q + M + s/16 ≤ (2+9+4)s/64 < s/4.

The same tape structure suffices for every visit. In particular
there is no need to transmit the search history leading to this
minor when checking one fixed trial.

## 3. One probability bound for the whole recursion

For a fixed minor, t and disjoint mask tuple, under the product of
the marginal laws the rectangle ∏ᵢ E(t,Aᵢ) has probability at most
2^(−bks/2) by (2). Under the actual law, its portion on which
j ≤ bks/8 has probability at most 2^(−3bks/8), directly by summing
atom probabilities. This step uses no independence under P.

There are at most 2·3^n oriented minors, at most 2^(ks) mask
tuples per minor and at most 2^((b+1)s) transcripts. Since
k ≥ 8, ks ≥ 8n and b ≥ 128,

    3n + ks + (b+1)s − 3bks/8 ≤ −bn.

Consequently

    P[any failed trial at b on any minor and J ≤ bn] ≤ 2^(−bn).    (3)

Indeed choose the minimising tuple on the failed partition and
use bn ≤ bks/8. The count already includes every possible size s.
Trials are deterministic functions of minor, b and order, with
no inherited comparisons. The choice of which trials to visit may
depend arbitrarily on earlier comparisons and coins.

Let B be the maximum of 128 and all failed budgets on all minors.
This is finite on every order, even outside the support. If needed
the algorithm can simply sort a minor once b ≥ ceil(log₂(2s)).
This convention also makes the set of budgets finite. Pointwise B
is at most 128 + J/n plus the sum of budgets failing with J ≤ bn
on the support. By (3),

    E B ≤ 128 + E J/n + Σ_{b≥128} b 2^(−bn) = O(1 + E J/n).

## 4. Cost on a fixed order

At each recursive node the trials cost O(sB) by doubling. Conditional
on the whole order, expected total size at depth l is at most
n(63/64)^l, so this charge sums to O(nB). For local solves use
O(s(L(d)+1+log₂(n/s))) expected comparisons per successful node.
This follows from a=64kd, k ≤ 9n/s and the general rate, or by
sorting when L(d)=1+log₂ d. Direct fallback sorting at the budget
cutoff already fits O(sB).

For clarity, at depth l pad to 2^l nodes with zeros and write X
for their total size divided by n. Concavity bounds their total
size-log charge by nX(l+log₂(1/X)), with zero interpreted by
continuity. Since x log₂(1/x) ≤ 2√x for x≥0, its expectation is
at most n(l(63/64)^l + 2(63/64)^(l/2)). Summing gives O(n).
Finite expected volume also gives almost sure termination.
Averaging proves (1).

## Scope

If linear comparisons fail, choose a record sequence of rates R
and d with L(d)=o(R). Then E J is Ω(nR). Thus in the definition
of J even the **best** choice from the indicated suffixes must
sometimes exhibit large dependence. The maximum can use a minor.
The [earlier obstruction](EXCHANGE_VIEWS.md) uses the original
matroid and also gives high probability at slightly smaller scales.

Here is why this alone does not finish the problem. Fix d=1 and
take N parallel classes of 1024 elements each, with no dependencies
between classes. Order the classes by a uniform random permutation
and keep each class consecutive in fixed internal order. At the
root k=8. Use one slice per class. For any fixed choice of lists,
each marginal assigns probability 1/N! to its observed order, and
the joint probability is also 1/N!. Hence J ≥ 7 log₂(N!), even
though a tournament inside each class suffices. A useful next step
would be to charge only dependence between groups that still
interact in the matroid.

[Lean](../../LinearMatroid/CubeSearch.lean) verifies the weighted
boost estimate, coverage and exponent arithmetic, product estimate,
union bound arithmetic and a geometric depth budget. The
[forecast ledger](../../LinearMatroid/ForecastChain.lean) and
[matching](../../LinearMatroid/ExchangeViews.lean) have separate
proofs. The comparison algorithm, probability argument and full
recursive cost analysis are written proofs.
