# Faster progress for every fixed release size

[Randomising the starting density](SMOOTH_COLOURS.md) now gives arbitrarily small recursive volume for every fixed witness size.

We can bypass the [four-set probes](ANCHOR_BRIDGE.md). Ask about
every pair of **colours** simultaneously, using the same weight
labels throughout. If an earlier sample already found many winners,
stop. Otherwise those earlier winners are a small set of keys on
which we can afford a very large family of exact problems.

## The result

Fix a basis B of q rows in any n-label matroid. Minimise with
strict tie breaking. Let F(T) be the free greedy answer after
contracting B − T, keeping all remaining labels as candidates.
It grows with T, has size |T| and consists of genuine winners.
Write

    Uₖ(S) = ⋃_{|J|≤k} F(S ∪ J),      Uₖ = Uₖ(∅).

Put H = 1 + log* n and L = ⌈H log₂²(2H)⌉. Fix an integer d ≥ 2.
There is an always correct procedure reporting a set W of winners.
Write Finish for the event of reaching the final level. On every order

    E[comparisons] ≤ O_d(L^(1−1/d) (E|W| + n Pr[Finish]))
    On Finish, W ⊇ U_{2d}. Otherwise |W| ≥ n / ⌈L^(1/d)⌉^(d−1).

We need no representation and charge only comparisons.

**Consequence.** Suppose that on each remaining minor one can
choose B in expected linear comparisons with |U_{2d}| ≥ δn for a
fixed δ > 0 on every run. Then exact optimisation uses expected

    O_{d,δ}(n L^(1−1/d))

comparisons. In particular four-row coverage gives
**O(n √H log₂(2H))**, compared with the [general bound](../general/FUTURE_TREES.md)
O(n H log₂(2H)). For every fixed d the ratio to that bound tends
to zero. We can also try a separate linear-cost procedure in each
minor, counting its decisions towards the δn threshold.

Indeed the displayed size alternative guarantees progress. On Finish the
number settled is at least δn, paying for the final level. Contract the reported
winners and repeat, deleting any independently certified losers.
Current H never increases and at most the initial n labels are
settled altogether. For choosing the better of two procedures
on a given input, run both against the same original minor.

The single-step result needs no promise on minors. A large U_{2d}
at the root alone does not imply the exact bound. For example on a
uniform matroid of rank at least 2d,
a reference disjoint from the first 2d labels gives |U_{2d}| = 2d.
Selection handles the uniform case separately. We have no universal preparation theorem.

## Four rows first

Use a parameter A = ⌈(2H)^6⌉. Sample S at rate 1/A and get U₂(S)
in expected O(n) comparisons. If it has at least n/⌈√L⌉ members,
return them. Otherwise let P be that small pool. Choose m = A³
colours independently and uniformly on the rows. For each pair of
colours form its union T. Solve F(T) first restricted to candidates
in P, then repair the entire batch. An empty colour is allowed.

* Restricted answers cost O(L |P|) expected comparisons altogether.
  Each key occurs at most m² times, polynomial in H.
* [Cross release](CROSS_RELEASE.md) bounds the expected total
  number of winners missed by P by m² q (2/m)³ A² ≤ 8q/A.
  This makes repairing **all** answers cost O(n) in expectation.
* Given the answers, [a single tall table](TALL_TABLE.md) returns
  all U₂(T) for another O(n log₂(2H)) expected comparisons.

Every four-row witness is covered. Choose the colours of any two
of its rows, padding to two distinct colours if necessary. Add the
other two rows in the table search. Smaller witnesses work too.
The final cost is O(n√L) on the full route in the sense of the
unconditional accounting below. Early stops cost only O(n).

## Two solver interfaces

The following earlier comparison bounds are used as black boxes.
Their internal proofs and this composition are mathematical arguments.

1. A family on u distinct keys, at most (2H)^c occurrences per
   key for a fixed c, costs expected O_c(u L) comparisons to
   optimise exactly. Take the direct sum and use the
   [repeated-key solver](../adaptive-tests/BLOCK_PILOT.md#4-exact-solution-with-polynomially-many-copies-in-h).
   Here H refers to the ambient n, even if u is much smaller.
2. Given guessed winning counts per key, the
   [count repair theorem](../general/KEY_SEAL.md) costs expected
   O(n + A e) on n keys for total absolute error e, since A
   dominates its error coefficient. Counts determine all separate
   answers by uniqueness. In particular an empty forecast for
   F(S) costs expected O(n + A |S|) given S.

For a test T, keep the contractions and restrict the candidates to
P. Its greedy answer contains every member of F(T) in P. It has
size at most |T|, so its symmetric difference from F(T) is at most
2|F(T) − P|. Summing guesses by key cannot increase this total.
Thus we can repair without learning an order on P. Given F(T),
[contract it](PAIR_ENERGY.md#getting-the-reports) and run the
two-row search with basis B − T to obtain U₂(T) after adding
F(T) back. This also handles reference labels that win.

## The general construction

Use levels i = 1,...,d. Define m₁ = A and for i > 1 put

    k = 2(i−1),       mᵢ = A mᵢ₋₁^k.

All mᵢ are polynomial in H for fixed d. At every level draw a
fresh independent pilot Sᵢ of rate 1/mᵢ, except set S_d empty.
Maintain a pool Pᵢ of certified winners containing U_{2i}(Sᵢ).
For level one use exactly U₂(S₁). For each further level colour
the rows afresh uniformly with mᵢ colours. Take all k-subsets of
colours and use the contexts

    T = Sᵢ ∪ {rows whose colour is in the subset}.

We may enlarge A by a constant depending on d to ensure enough
colours and all bias estimates below. Compute F(T) restricted to
Pᵢ₋₁, repair and use one shared table for the U₂(T). Add the union
of the results to the old pool. Every list of at most k+2 extra
rows has all but at most two covered by one colour subset. This
proves the pool invariant. The final pool contains U_{2d}.

### Miss estimate

Imagine drawing the whole experiment even if stopping early.
For an individual context its row bits are independent at rate
p ≤ (k+1)/mᵢ, independent of the previous pilot of rate b = 1/mᵢ₋₁.
The higher-order [cross-release argument](CROSS_RELEASE.md#where-the-cube-comes-from)
gives

    E |F(T) − Uₖ(Sᵢ₋₁)| ≤ O_k(q p^(k+1) / b^k).

For completeness, condition on the union of the test and pilot.
Write u = p+b−pb. The test is a product sample of this union at
bias α = p/u ≤ 1/4. For each possible winner, the test sets
winning it and missing it on the complement plus any k rows
are (k+1)-intersecting, by monotonicity. The actual pilot contains
the complement. The union has expected rank qu, and only its
winners can occur. A bias bound O_k(α^(k+1)) thus suffices.

Here is an elementary proof of the needed bound. Shift a
t-intersecting family left until stable, replacing j by i < j
when possible and when the result is absent. This preserves
product mass. A new bad pair must involve a moved set and an
unmoved set containing j but not i. The latter's shifted mate
was present, contradicting intersection with the former's
original. Two moved sets preserve their intersection. Termination
follows by summing indices. Every member of the stable family
has a prefix with at least t more members than nonmembers.
Otherwise take its first t−1 members together with the first
|member|−t+1 nonmembers, where |member| denotes the set size.
The new set has at least as many entries in every prefix, so can
be reached by left shifts, but intersects the original in only
t−1 positions. Finally the probability a biased walk hits excess
t is at most (α/(1−α))^t. Flip all bits through the first hit,
injecting these strings into strings of greater mass by exactly
the reciprocal factor. This proves the estimate for t = k+1.

There are at most mᵢ^k contexts. Their expected total misses
are O_k(q mᵢ₋₁^k / mᵢ) = O_k(q/A). No independence between
contexts is needed. Multiplying the miss count by the indicator
of reaching this level can only lower its expectation. This is
why conditioning the sampling theorem on a small previous pool
is unnecessary.

### Stopping and accounting

Put t = ⌈L^(1/d)⌉. At each level i < d return Pᵢ immediately
if |Pᵢ| ≥ n/t^(d−i). Always return P_d if reached.

The first level costs expected O(n). Each later repair contributes
O_d(n) in unconditional expectation by the preceding estimate.
Table work on a reached level costs expected O_d(n log₂(2H))
given its contexts. If any later level is reached then the final
output has size at least n/t^(d−2) or contains U_{2d}. Charge the table work to
t^(d−1) times the size of W on an early stop, or to t^(d−1)n
on Finish, using log₂(2H) = O_d(t).

The restricted solve at level i costs expected O_d(L |Pᵢ₋₁|)
given the previous pool and contexts. Reaching it implies

    L |Pᵢ₋₁| ≤ t^d n/t^(d−i+1) = n t^(i−1).

Stopping at this level or a later one gives a budget at least
this large, since t^(d−1) times n/t^(d−i) is n t^(i−1).
At the final level we budget n t^(d−1) irrespective of output.
There are only d levels. Even on the first possible stop the
budget is at least n, covering the unconditional repair estimates.
This proves the claimed bound. The final-level term matters when
the target is small. We cannot charge a costly full search for a
tiny union solely to the number of winners it found.

## Verification scope

[Lean](../../LinearMatroid/ColourTower.lean) proves colour coverage,
the intersection implication for any k, the sampling scale inequality
and the stop-price calculation. The [three-intersection bound](../../LinearMatroid/CrossRelease.lean)
already covers the four-row sampling step. The general shift proof,
shared-table cost, solver interfaces and composition remain written
arguments. [Checks](../../scripts/check_colour_tower.py) compare
three levels to direct scans on 150 small binary instances, using
small colour counts and exact scans in place of paid solves. They
check the pool inclusion, forecast error and residual lifting.
