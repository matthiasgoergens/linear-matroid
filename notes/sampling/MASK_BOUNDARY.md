# When two samples disagree, certify more labels

[Exact feedback](QUARTER_FEEDBACK.md) charges the insertion bonus and two list forecasts together at quarter rank.

[All filter changes](FILTER_CHANGES.md) recover the entire table of
one-bit effects with expected linear overhead at constant sampling rate.

[Group insertions](GROUP_VICTIMS.md) turn variation into extra
certificates for stratified samples and overlapping random groups.
They also improve the independent single-label bound.

[A fresh half of the survivors](FILTER_RESIDUAL.md) is almost a
basis when sampling stalls. A certificate algorithm just on balanced
instances with small random rank deficit would lower the paid threshold
below 3/4.

[Correlated filters](FILTER_COUPLING.md) separate the paid sample
from the rank analysis by coupling a different extension to each
label. Sampling pairs together gives a linear net gain on a family
where the ordinary independent filter loses at every rate.

The ordinary [sample filter](SAMPLE_CUT.md) certifies every label
rejected by the sample. There is a second source of certificates
at the same comparison cost. Test **all single insertions** and
collect the distinct sampled winners that lose their places. Even
if thousands of insertions displace the same winner we count it
only once.

The size of this bonus controls how much the *entire filter output*
can depend on the random coins, for each fixed input order. In
particular at the [paid sampling endpoint](../prediction/PAID_DENSITY.md) almost
every bit must be predictable if we know the order and hide the
coins, even though almost none are predictable if we know the coins
and have a linear comparison budget.

## A quantitative alternative on every input

Minimise in a fixed strict order on n ≥ 1 labels. Sample S
at independent rate 0 < p ≤ 1/2, solve its restriction once and let
K(S) contain every label increasing rank over its cheaper sampled
predecessors. Thus F(S) = S ∩ K(S) is the purchased greedy basis.
Write z = E|K(S)| = E r(S)/p. For an independent copy T set

    D = E |K(S) △ K(T)|.

**Theorem.** In expected O(n) additional comparisons we can certify
at least

    n − z + p² D² / (4 (1−p) z)                              (1)

global losers in expectation. When z = 0 all labels lose. The second
sample is for analysis only. The algorithm needs neither D nor z.

For x outside S insert x alone. If F(S) spans x, find the most
expensive element in its fundamental circuit including x. If that
element is b ≠ x then b loses upon insertion. Indeed greedy evicts
the last member of this circuit, by the single-insertion rule. If
unspanned, x just joins. One [batched maxima](../../THEORY.md#verification-and-sampling)
call handles all the circuits simultaneously. Sample rejections and
outside self-rejections give the usual complement of K(S). Every
distinct evicted b is a further certified loser by monotonicity of
rejection. These labels belong to F(S), so the counts add.

Let hᵢ(S) count the absent coins whose insertion changes the bit
1[i ∈ K(S)] from one to zero. This ignores the coin at i. Write
V for expected distinct evictions and A for expected evictions
counted with multiplicity. Independence gives

    V = p Σᵢ Pr[hᵢ > 0],       A = p Σᵢ E hᵢ ≤ (1−p) z.

Indeed only a surviving absent label can evict a sampled winner,
and it can evict at most one. This last bound would fail for an
arbitrary family of monotone tests.

## A Boolean inequality with a short induction

For any decreasing Boolean function f of independent rate-p coins
write h for the number of zeros whose flip kills f. Then

    Var f ≤ E √h ≤ √(Pr[h > 0] E h).                          (2)

For the first inequality induct on the dimension. Constants are
immediate. The zero and one slices have means a ≥ b and pivotal
counts h₀,h₁ within their slices. Put d = a−b. On the zero slice
the new coordinate contributes the indicator j = f₀−f₁ to h.
By the triangle inequality for the Euclidean norm,

    E √(h₀+j) ≥ √((E √h₀)² + d²) ≥ v(a) + p d²,

where v(a) = a(1−a). For the last step square both sides and use
2p v(a) + p²d² ≤ 1. On the one slice use the induction bound v(b).
Mixing gives (1−p)v(a)+p v(b)+p(1−p)d², exactly the variance.
The second inequality in (2) is Cauchy–Schwarz.

Apply (2) to each survival bit. Two independent samples disagree
with probability twice its variance. Summing and using Cauchy–Schwarz
once more gives

    p D ≤ 2 √(V A).

This proves (1). For example at rate 1/2, disagreement on at least
a tenth of all labels in expectation buys at least n/800 additional
certificates, regardless of the matroid or input order.

## Implications for the arbitrary matroid problem

Apply this to the reversed dual of rank k in the paid game, with
a = d/(d−1), p = 1/(2a). Dual losers are original winners. The
expected score after paying for S is at least

    n/2 − k/p + (k − E r(S))/p + V.

On the critical priors with g = 1−p/2−θ_d the score is at most o(n)
by [the paid inequality](../prediction/PAID_DENSITY.md#where-the-new-endpoint-comes-from).
Hence, averaging also over orders,

    k − E r(S) + p V ≤ gn + o(n),
    E D / n ≤ (2/p) √((1−p)g/p) + o(1).

Here V in the first line is also averaged. For the second line use
z ≤ n and concavity of the square root. In particular **if g tends
to zero**, the following all hold with expected error o(n).

* There is one set Z depending only on the order, given by majority
  survival over the coins. It contains the true dual optimum.
  Its distance to K(S) is at most D in expectation since majority
  beats an independent draw. Its size is n/2 up to o(n) in expected
  absolute error. Indeed p|Z| = E_S |Z ∩ S| for each order and
  F(S) differs from Z ∩ S by at most the filter error.
* One solved sample predicts F(T) as K(S) ∩ T for **any coupling**
  of S and T with the same product marginals given the order.
  Triangle inequality via Z costs at most twice the mean D. At
  p = 1/2 this includes complementary halves. For p approaching
  1/2 from below take disjoint masks and leave the remaining o(n)
  labels unused in expectation.
* This prediction can be made exact with o(n) expected additional
  paid labels and O(n) expected ordinary comparisons. Use one
  [repair square](../repair/SQUARE_REPAIR.md#four-corners) at rate q tending
  slowly to zero. With e expected errors the expected paid size
  is at most 2qn + 2e/q by the repair estimate, so take for example
  a dyadic q within a factor of two of min(1/2, √((e+1)/n)). Empty calls cost nothing. One
  purchased sample therefore suffices for any fixed number of
  coupled samples up to lower-order paid cost.
* Conversely every linear comparison experiment has o(n) advantage
  over fair guesses for **Z itself**. Otherwise use its guesses
  for K(S) on a fresh sample, contradicting the [endpoint marginal
  bound](../prediction/PAID_DENSITY.md#equality-forces-an-unpredictable-filter).
  Thus a hard endpoint would require a hidden, nearly sample-invariant
  set of twice the size of the dual optimum in the limit p → 1/2.

This does not show that g tends to zero or give a cheap way to
find Z. The simultaneous predictions still require the first solve.
A uniform lower bound on D/n is impossible even for balanced filter
sizes. For instance let half the labels be loops and put a uniform
matroid of rank floor(pn/2) on the other half. The filter differs
from the nonloops by O(√n) in expectation by the sample rank identity
and the binomial standard deviation. Here Z is easy to approximate.

## Checks

[Lean](../../LinearMatroid/MaskBoundary.lean) proves the product-cube
inequality 2t Var f ≤ E h + t² Pr[h > 0] for every nonnegative
rational t, equivalent to the outer inequality in (2) by optimisation.
It uses a rational induction carrying a credit for previously seen
pivots. [Single insertion](../../LinearMatroid/MaskReplay.lean) already
bounds the change in actual greedy answers. The matching of circuits
to evictions, aggregation and paid consequences are written arguments.
Run `python3 -B scripts/check_mask_boundary.py` for exact enumeration of all
five-column binary matrices with two rows, three rates and every mask.
