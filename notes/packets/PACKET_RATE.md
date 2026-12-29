# Repeated keys priced by rank or by count error

[Square-root repair](../repair/ROOT_REPAIR.md) matches the ordinary rate at
linear total count error. [Combined passes](../repair/HYBRID_PASSES.md)
give O(n H log₂(2H+k/n) log₂(2+k/n)) expected comparisons on n keys
with count error k and H = 1 + log* n.

[A random level](../lower-bounds/LEVEL_REPLAY.md) can force Ω(n log* n) comparisons
to learn an order for fresh tests with hindsight matchings.
[Count-based optimisation](SHUFFLE_COUNTS.md) solves every matroid
on that hierarchy in expected linear comparisons, even for arbitrary
sibling permutations.

Let m ≥ 1 distinct keys occur arbitrarily often in a matroid. We want
the canonical minimum basis, breaking ties within each key by a public
order. Let H = 1 + log* m. All costs count only comparisons of keys.

**Result.** On every order the expected cost is

    O(m H log₂²(2H + k/m)),                                      (1)

where k can be the rank, corank, or the total absolute error of any
supplied predictions of the number of wins at each key. No error bound
is required by the algorithm. This includes exact integer submodular
greedy increments with a forecast, via [symmetric copies](../repair/COUNT_REPAIR.md).
An application is [conditional decisions](VIRTUAL_PACKETS.md).

This extends the [polynomial multiplicity estimate](../adaptive-tests/BLOCK_PILOT.md#4-exact-solution-with-polynomially-many-copies-in-h)
to arbitrary density. In particular a polynomial in H times m
**rank** suffices for the ordinary comparison rate per key even
with unboundedly many copies. For very small errors retain
[linear plus error](../general/KEY_SEAL.md), and for very large errors keep
[one forest](../repair/COUNT_REPAIR.md) or sorting. The new estimate helps
between these regimes.

## Length first

Let V be the number of occurrences. Split keys into consecutive
pieces of at most M = max(1,⌈V/m⌉) occurrences. There are at most
2m piece keys and comparisons between them cost at most one original
comparison. Let H now use 2m and take L = ⌈H log₂²(2H)⌉,
P = L ⌈log₂(2L)⌉. Choose

    c = ⌈log₂(2 M H P)⌉,     D = 2^c.

Run [changing the reference basis](../general/KEY_FLOOD.md) with its sampled
anchors, replacement, decoder, two forecast rows per key and final
cover minimisation. Use the same c throughout. The only changes to
the exact version in BLOCK_PILOT are the following uniform parameters
in a node of u keys, with l = ⌈log₂ u⌉.

* Sort if l ≤ 16c.
* Otherwise close a component when it exceeds a = D l keys.
  Sample anchors independently at rate 1/l.

Here are details ensuring no constant depends on M. Each split has at
most u/(a+1) triggers. Its expected permanent count is at most
(1+l)u/(a+1) ≤ 2u/D, by the geometric tail at each trigger fixed
before sampling. The padded ordered trigger and date header uses
O(l floor(u/(a+1))) = O(u/D) bits. There is no need to write an
empty header. Reserve a sentinel for unused slots.

As in [the pass analysis](../general/KEY_FLOOD.md#comparison-and-error-accounts),
with v bad keys the hypothetical code costs at most 4cv + O(u/D)
bits. Use probability 1/D for both masks, geometric tail counts
and c bits per bad win count. The 16c probe parameter makes the next
bad count at most v/4 plus the permanent count plus O(u/D).
After c passes the expected number is O(u/D). The changing-basis
argument and the certified crossing cover are unchanged. The expected
number of wrong occurrence bits charged here is O(Mu/D) including
forcing the triggers. Comparisons cost O(uc²), including sorting
the sampled anchors. These are conditional bounds at each entry.

**Uniform depth.** Each child has at most D l keys. Its logarithmic
size is at most c + h for h = ⌈log₂ l⌉. If the child itself splits,
then h > 15c, so the grandchild has at most

    2^c (c+h) ≤ 2^(h−1) ≤ l

keys. Thus at most O(H) splits occur along any path (iterated
ceiling logarithms have the same integer tower cutoffs). Child sizes
sum to at most parent size. Total internal volume is O(mH), and
terminal sorting costs O(mc). The resulting expected bit error is
O(mHM/D) = O(m/P). Count error is no larger. Apply the existing
[exact count repair](../general/KEY_SEAL.md) once with fresh coins for expected
O(m) comparisons. This proves (1) with V in place of k.

## Two transfers with the same rate

For rank r, follow [whole-key thinning](../batches/SPAN_BATCH.md#from-occurrence-count-to-rank).
At depth j the expected number of keys is at most m/2^j. On ascent,
given the sample optimum, the [occurrence filter](../batches/OCCURRENCE_FILTER.md)
retains every winner and at most 2r occurrences in expectation.
Use the length result on that restriction. The logarithmic spanning
bill of the filter fits the same bound, since its expected demand
is at most 2r. Stop at at most one key, with no comparisons.
Reverse and dualise for corank.

For forecast error k, instead use the [two-step thinning path](../general/KEY_SEAL.md#4-replace-rank-by-prediction-error)
without changing the coins or forecasts. Split symmetric copies at
the predicted prefix, using at most 2m keys. At each ascent release
rows and then restore outsiders. The filter in each orientation has
expected demand at most 2k and each residual rank has expectation at
most 3k. These are the rank bounds in that reduction, before it
chooses its terminal algorithm. Use the rank result just proved on
each residual. No actual error count is needed.

For either transfer fix H at its top bound. The function

    (u,v) ↦ u log₂²(2H + v/u)

is nondecreasing and jointly concave, with zero value at u = 0,
taking H ≥ 2 throughout. Indeed the square of the natural logarithm
has nonpositive second derivative above e, and this is a perspective.
Jensen therefore bounds the two bills by the same geometric sum,
with a = log₂(2H + O(k/m)) ≥ 1,

    O(mH Σ_{j≥0} 2^(−j) (a+j)²) = O(mH (2a²+4a+6)).

Use r instead of k in the first transfer. Conditional expected costs
are taken with fresh randomness on the actual residual. The size
and demand estimates need no mutual independence.

[Lean](../../LinearMatroid/PacketRate.lean) checks the two-step descent and
the finite quadratic thinning sum. The probabilistic algorithm and
composition with the earlier results are written proofs.
