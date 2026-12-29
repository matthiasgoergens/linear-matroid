# Pay for the geometric mean of keys and errors

Give n ≥ 1 distinct keys any number of occurrences in a matroid or
a batch of matroids. Minimise in a common strict key order, breaking
ties within keys publicly. Forecast the total wins per key, with k
the sum of absolute errors. Write H = 1 + log* n and L = ⌈H log₂(2H)⌉.

**Theorem (written proof).** Recover every canonical basis exactly
in expected

    O(n + L √(nk))                                             (1)

key comparisons on each order. For k ≤ n we also get

    O(n + L k (1 + log₂ min(L,n/k))).                           (2)

Use zero for the error term at k = 0. No estimate of k is required.
With zero forecasts use total rank for k. The same results hold for
integer submodular greedy increments by [symmetric copies](COUNT_REPAIR.md).

In particular **total rank O(n) suffices for the ordinary O(nL)
rate even if the number of matroids is unbounded**. The same holds
for total forecast error O(n), allowing cancellations. This removes
a factor log₂(2H) in this regime from [packet rates](../packets/PACKET_RATE.md).
For denser problems [combining global and local passes](HYBRID_PASSES.md)
uses (1) as a terminal solver.

## A transformation between two problems

Fix an upper bound N = max(2,n) on original keys and use L at N.
Suppose an exact algorithm on V occurrences of u nonempty keys costs
at most R √(uV) expected comparisons, uniformly for u ≤ N. Call this
the volume solver. Sorting gives R = O(log₂(2N)) since V ≥ u.

Then count repair on n keys with error k costs at most

    C(n + √(nk)) + 128 R √(nk),                                (3)

for an absolute C. To see this use the [two thinning paths](PRICE_ROUNDS.md#from-volume-to-error).
Here are the details relevant to the constant. First replace the
matroid by symmetric copies and split each key into the predicted
prefix and the remainder. Clip forecasts first. The true answer on
the copies is a prefix per key, so there are at most k bit errors.
Recover the original bases at the end by minimising public tie cost
at the recovered counts.

Thin the two sides independently by fair coins on their virtual
keys. Freeze missing predicted winners by contraction and missing
predicted losers by deletion. On ascent at depth i release rows
and then restore outsiders. Each of these two steps sees at most
2n/2^i keys in expectation. The [path argument](CORE_REPAIR.md#4-follow-one-path-through-nested-samples)
gives an expected residual rank at most 3k in the working polarity.
Indeed the filter keeps at most 2k occurrences in expectation on
the changing side, and there are at most k other winners after the
persistent decisions are fixed. Restoration uses reversed dual order
for the residual solve.

For each residual apply fair whole-key restriction thinnings with
fresh coins. On ascent at depth j use the [occurrence filter](../batches/OCCURRENCE_FILTER.md)
then the volume solver. Absent tasks have size zero. Per arrow and
pair (i,j), if u,V denote keys and occurrences after filtering,

    E u ≤ 2n / 2^(i+j),      E V ≤ 6k.

The second estimate follows by conditioning on the residual problem
and using twice its rank. Merge virtual pieces back to original keys
before invoking the volume solver. Their comparisons and ties are
simulated by the inherited order. Each path starting on v keys ends
after ⌈log₂(2v)⌉ thinnings by sorting the bottom, costing O(1) in
expectation by the second moment. The expected number of nonempty
paths is O(n).

Cauchy–Schwarz gives E √(uV) ≤ √12 √(nk) 2^(−(i+j)/2).
Summing, split each index by parity. Each of the four combinations
has geometric sum at most four. With two arrows and √12 ≤ 4 the
total charge is at most 128 √(nk). [Logarithmic spanning](../batches/SPAN_BATCH.md)
for the filters costs O(z + √(zK)) on z keys and demand K, by
log₂(2+x) = O(1+√x). The same bounds hold for prefilter key counts
and expected demands, using j = 0 for outer filters. Summing these
terms proves (3). Independence between u and V is unnecessary.

## Make the volume rate contract

On u keys and V occurrences run [grouped prediction](../general/GROUP_FUTURE.md)
with fixed accuracy δ = 1/256². This costs

    O(u H log₂(2HV/u)) = O(L √(uV))

by V ≥ u, and gives count error k ≤ δV. Apply (3) using the
**previous** volume solver. Its contribution involving R is at
most R √(uV)/2. Everything else fits C′ L √(uV). Thus we have a
new volume solver with

    R′ = C′ L + R/2.

Iterate ⌈log₂(2+log₂(2N))⌉ times from sorting, then apply (3)
once more. This proves (1). All recursive calls terminate since
they decrease the solver version. The volume algorithm is the
induction object, so sorting never needs to fit a zero-error bill.

## Stopping at the error density

Now run [the square with one coin per key and role](COUNT_REPAIR.md#repair-with-one-coin-per-key-and-role).
At a terminal node with v virtual keys and e wrong bits, the net
count error is at most e. Apply (1) for O(L(v+e)) by the arithmetic
mean bound. At internal nodes the square uses O(v) expected comparisons,
has expected total child key count ≤ 2pv+2e/p and total child errors
≤ 2e. This is exactly the [joint recurrence](JOINT_REPAIR.md#terminal-cost-and-recurrence).
With Dₕ = 2^(2^h) it gives, at any height h with Dⱼ ≤ L for j < h,

    O(n + Ln/Dₕ + 2^h L k).

Take the least h with Dₕ ≥ min(L,n/k). For unknown k use the
[budget search](SAMPLE_POTENTIAL.md#stop-at-the-density-of-errors)
with fresh coins and interleave (1). This proves (2), including
k = 0. The bound matches the ordinary sparse repair calculation.

## Scope

[RootRepair.lean](../../LinearMatroid/RootRepair.lean) checks finite
pooling of square-root charges, the two-index geometric sum per
parity and the contraction inequality after clearing denominators.
Use rational lower approximations for real square roots in the
finite inequalities and pass to the limit. [KeySeal.lean](../../LinearMatroid/KeySeal.lean)
checks iteration and [JointRepair.lean](../../LinearMatroid/JointRepair.lean)
the square reduction. The algorithmic and probability arguments
are written mathematics. Only key comparisons are charged.
