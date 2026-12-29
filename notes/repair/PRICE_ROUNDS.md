# Exact repair with a subpolynomial price for dense errors

Suppose n keys in one hidden strict order occur arbitrarily often in
a family of matroids. Ties among occurrences are public. Guess one
integer per key, its total number of winning occurrences, and let k
be the sum of absolute errors. Put

    H = 1 + log* n,    L = ⌈H log₂(2H)⌉,    P = L ⌈log₂(2L)⌉.

**Theorem (written proof).** For any integer D ≥ 2 we can find every
canonical minimum basis exactly in expected

    O(n L · 2^O(√log₂ D) + P k/D)                              (1)

key comparisons on every order. There is also the sparse bound
O(n + P k). Neither algorithm needs k. Structural work is free.
This applies to integer submodular greedy increments by
[symmetric copies](COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies).

**Comparison with existing bounds.** The example of H^c matroids on
subsets of n keys for fixed c ≥ 0 gives n H^(1+o(1)) here. The earlier
[packet rate](../packets/PACKET_RATE.md) already gives the sharper
O_c(n H log₂²(2H)) for that example. The sparse estimate above improves
the previous error coefficient. [Square-root repair](ROOT_REPAIR.md)
reuses the two paths below with a different charge, and
[combined passes](HYBRID_PASSES.md) give a stronger dense bound.

The idea is to buy a discount on errors repeatedly. A single very
accurate prediction has a large per-key price. Instead make a less
accurate prediction and feed its counts into the previous exact
solver. Two nested sampling paths let us apply this trick even when
the number of copies dwarfs the prediction error.

## Starting rate

Fix a bound N ≥ 2 on original keys, using H,L,P at N. At entry take
N = max(2,n). The [repair bootstrap](../general/KEY_SEAL.md#5-turn-the-rate-around)
works unchanged with our smaller L. In its equation (6) use
[future splits](../general/FUTURE_TREES.md) wherever an ordinary
solve on individual occurrences appears. Up to N² occurrences the
ordinary rate is O(L), and above that size sorting the original keys
costs O(1) per occurrence. The earlier terminal construction in
Sections 2–4 only requires H ≤ s and P ≤ s. With s a large constant
times P and h = ⌈log₂(s⁹)⌉ the cost outside the bottom solves is
O(u + (1+h)Lk) = O(u + Pk) for u keys. The same halving of the
fallback coefficient proves the sparse bound. This saves a factor
of order log₂(2H) in the error term of that note.

## One discounted round

Suppose we already have an exact solver at expected cost

    a u + b k

for every u ≤ N and every multiplicity, forecast and order. Assume
a ≥ 1 and write b₀ ≥ L for the starting error coefficient, a fixed
absolute multiple of P. For integers Q,D ≥ 2 let

    M = (QD)^4,       g = H Q ⌈log₂(2HQD)⌉.

We construct an exact solver whose coefficients satisfy, for an
absolute C ≥ 1 independent of all parameters,

    a′ ≤ C(a+g),           Q b′ ≤ C(b + b₀/D).                (2)

Subdividing a key always uses consecutive pieces in its public tie
order. Before calling the previous solver on a minor, merge the
pieces back, adding their predicted counts. This cannot increase
absolute count error. Reversal includes reversal of public ties.
Aggregate true counts recover the actual bases by minimising public
tie cost at fixed counts, as in [aggregate recovery](../general/GROUP_FUTURE.md).
Use fresh internal coins at every solve.

### Predict on a bounded volume

We need the accuracy dependence in [grouped prediction](../general/GROUP_FUTURE.md).
For m groups of size at most w and any integer q ≥ 1 its proof gives
at most wm/q wrong bits in

    O(m J q log₂(2Jw)) comparisons,       J = 1 + log* m.

Indeed use η = 1/(8q), K a sufficiently large absolute multiple of q
in Sections 2–4 there. Stop at a fixed large cutoff or when the local
ceiling log is at most C₀q. Above this threshold the sum along a key
path of inverse cubed ceiling logs is O((C₀q)^(−3)) by geometric
decay. All code constants stay uniform. The terminal sorts now cost
O(qm) altogether. This justifies growing q with the input.

At combined sampling depth s ≥ 0 put

    wₛ = 2^⌊s/2⌋,    qₛ = Q wₛ,    Mₛ = M 2^(2s).

On V occurrences of u nonempty keys take the actual piece cap
w = min(Mₛ,⌈V/u⌉). Then m ≤ u + V/w, hence

    wm ≤ 3V,             m ≤ 2u + V/Mₛ.

The first inequality prevents charging for empty capacity when the
old solver is expensive per error. Call that solver on the predicted
counts. Total expected cost is at most

    a u + 3b V/qₛ + O(Fₛ (u + V/Mₛ)),
    Fₛ = H qₛ ⌈log₂(2H Mₛ)⌉.                                 (3)

Here V ≤ N² ensures J = O(H). For V > N² just sort the original keys.
If Mₛ ≥ √N then Fₛ pays the logarithm, otherwise V/Mₛ ≥ N^(3/2)
pays for the sort. Empty problems are free. We have

    Fₛ = O(g (1+s) wₛ),      g/M = O(b₀/(QD)),

the latter by log₂(2HQD) = O(QD log₂(2H)).

### From volume to error

Use precisely the [two sampling paths](../general/KEY_SEAL.md#3-replace-volume-by-rank)
of Sections 3–4 there. Here are the bounds needed to change their
prices. Work on symmetric copies so count error becomes bit error
after clipping. Split the forecast prefix from the rest at each key.

* On the outer path thin both sides independently by fair coins on
  virtual keys. At ascent i release the missing predicted winners,
  then restore the missing predicted losers. The expected number of
  keys at this level is at most 2u/2^i. The dual and primal filters
  respectively retain at most 2k occurrences in expectation on the
  changing side. Fix old winners on release and old losers on
  restoration on the other side. The remaining rank in the working
  orientation (primal on release, dual on restoration) is at most
  the retained count plus k. This uses the monotonicity of both
  mistake counts along the path.
* For each such rank problem thin its keys independently in a fresh
  inner path. At ascent j keep sampled winners and occurrences that
  win when their key alone is restored. Conditional on rank r the
  expected volume retained is at most 2r by the
  [occurrence filter](../batches/OCCURRENCE_FILTER.md). Solve it by
  (3) with s = i+j. Thus per pair of depths the expected number of
  keys is O(u/2^s) and the expected volume is O(k). These estimates
  condition on the larger sets before each thinning, never on which
  sampled answer occurred.

Stop each path after ⌈log₂(2v)⌉ thinnings for v starting virtual keys,
sorting its bottom. The second moment of the bottom size is bounded,
so the expected cost is O(1) per nonempty path. The number of inner
paths is bounded by twice the sum of outer key counts, in expectation
O(u). None of these charges depends on the occurrence count.

For either filter with z keys and spanning demand K use
[logarithmic spanning](../batches/SPAN_BATCH.md). Since K is bounded
by the retained count, expected demand is O(k) at each pair of
depths. Charge outer filters at s = i. For z > 0 use

    z log₂(2+K/z) = O(z log₂(2Mₛ) + K/Mₛ),

by factoring out Mₛ. This fits the Fₛ terms of (3). Paying K at full
price would invalidate the discount.

Sum over i,j ≥ 0. The a term costs O(au). The key part of Fₛ costs
O(gu) since wₛ/2^s ≤ 1/wₛ. The volume part costs O(gk/M) since
wₛ/2^(2s) ≤ 1/wₛ. The old error charge costs O(bk/Q). Indeed
wᵢ₊ⱼ ≥ wᵢ wⱼ and 1+i+j ≤ (1+i)(1+j), and the one-dimensional
series ∑ (1+i)/wᵢ converges. These estimates prove (2).

## Iteration

Round D up to D′ = 2^(t²) for t = ⌈√log₂ D⌉. Use D′ throughout
(2) and Q = ⌈2C 2^t⌉. Increase the absolute starting price in g if
necessary to cover a₀. After i ≤ t rounds induction gives

    aᵢ ≤ (2C)^i g,              bᵢ ≤ b₀ / 2^(ti).

Indeed the additive floor b₀/D′ is at most the inductive upper bound
on bᵢ. Each round invokes a strictly earlier algorithm. Finally
g = O(L 2^O(t)) and bₜ ≤ b₀/D. This proves (1).

## Choosing the discount without knowing the error

Run the sparse algorithm alongside this schedule, alternating individual
comparisons and returning the first completed result. In the schedule
try t = 1,2,… with D = 2^(t²). Give attempt t a budget Bₜ = A n L 2^(ct)
comparisons, with absolute A,c large enough to dominate four times
the first term of (1) and four times nL. Use a fixed number of fresh
independent attempts per t. Interleaving a sorting fallback as well
ensures termination on every random tape.

Once D ≥ Pk/(nL), enlarging A by an absolute factor if necessary,
each attempt fails to finish with probability at most 1/2 by Markov.
Using ⌈c⌉+2 attempts per t makes the expected tail geometric even
after the budget increase. The earlier budgets sum geometrically too.
Thus one algorithm takes expected

    O(min(n + Pk, n L · 2^O(√log₂(2 + Pk/(nL))), n log₂(2n)))

comparisons. In particular the near-single-solve batch estimate
requires no supplied degree c for the polynomial batch size.

[PriceRounds.lean](../../LinearMatroid/PriceRounds.lean) checks the
piece cap, a finite version of the depth sum for each parity and
the coefficient iteration in common integer units (clear denominators
including D′). The sampling reduction and uniform prediction bound
are written proofs. The algorithm permits exhaustive structural
search and makes no claim about total running time.
