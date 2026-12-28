# Compress a repeated-key problem using signed ranks

[One heavy key](HEAVY_KEY.md) forces quadratic capped cost for some
fixed groupings, even at constant error. It also gives explicit signs
against the uncapped correlation test below.

[Sampling rows](ROW_SKETCH.md) used a sum of ordinary matroid ranks.
Here we allow arbitrary rational coefficients of **either sign**, a
public modular offset and a fitting error. We only fit the orders
still possible. In particular, the matroids in the fit can have no
relationship to the original constraints.

Take a matroid on n occurrences of u distinct keys, 1 ≤ u ≤ n. Each
key has a hidden priority, with public tie breaks within it. Put
f(S) equal to the rank of all occurrences with keys in S. We want
the full canonical minimum basis. Count ordinary solver input volume
separately as in [union charging](UNION_CHARGE.md). Structural work
can include finite optimisation over all matroids on the keys.

## A signed formula

Suppose on all possible prefixes of keys we have

    f(S) = b(S) + Σ_j a_j r_j(S),

where b is modular with b(∅)=0, the coefficients are rational and
each r_j is an ordinary matroid rank on keys. Let

    W = Σ_j min(1, |a_j|) r_j(all),     V = n + W.

**Theorem.** We can solve the problem exactly, with expected bounds
on each input of

    O(u log₂⁴(2+V/u)) comparisons outside ordinary calls,
    O(√(uV) log₂(2+V/u)) ordinary solver input.                   (1)

In particular for W = O(n) and u = o(n) this uses o(n) of each.
A public integer multiplier of a rank can be arbitrarily large for
the same price. The theorem does not assume an efficient way to find
the formula. It can be chosen after earlier weight comparisons.

### Randomise only the fractional parts

For each nonzero term separately write |a_j| = m_j + p_j with m_j
integral and 0 ≤ p_j < 1. Replace the magnitude by m_j plus a fresh
Bernoulli(p_j) variable, retaining the sign. Solve all nonzero rows
once each in the **same** cheap-first order, even the negative ones.
The expected sum of ranks is W. Use the [dense batch bound](UNION_CHARGE.md#1-dense-batches)
with rank in place of ground volume. Its mean substitution argument
gives the bounds (1) for this stage.

Take the same linear combination of the resulting membership vectors
with rounded coefficients and add the modular vector. The true counts
of winning occurrences are exactly the increments of f along the
unknown order. For any one key, the forecast before clipping is
unbiased. Its variance is the sum of p_j(1−p_j) over rows where the
key wins. Thus the sum of the variances is at most W. Correlations
between keys are harmless. Clip each estimate to its multiplicity
interval and round to a nearest integer. For any integer target this
at most doubles absolute error, so the expected total absolute error
is at most 2√(uW) by Cauchy–Schwarz.

As in [count repair](../repair/COUNT_REPAIR.md), construct the symmetric copy
matroid on at most n elements, with predicted prefixes of these
lengths. The count error is the number of wrong bits. Run the
[repair square](../repair/REPAIR_FRONTIER.md#a-black-box-repair-calculation)
to the least height h with 2^(2^h) ≥ t = max(2,⌈√(n/u)⌉).
The expected terminal volume is

    O(n/t + (1+log₂ t) √(uW)).

The O(log₂²(2t)) internal squares each use at most
O(u log₂(2+n/u)) expected extra comparisons on the keys by
[sparse maxima](SPARSE_MAXIMA.md). This proves (1). Exact counts
recover the original basis by enumerating bases with those counts
and minimising the sum of tie indices. The key contribution to the
cost is constant on that list, and the refined optimum is unique.

## A criterion for the general problem

Here is a version for **inexact** formulas. For the actual key order
π write Δ_π for the vector of successive increments indexed by key.
Let

    e = ‖Δ_π f − b − Σ_j a_j Δ_π r_j‖₁,

using b also for its coefficient vector. The very same proof gives
expected count error at most 2e + 2√(uW). One may choose any fixed
repair parameter t ≥ 2, paying

    O(n/t + (1+log₂ t)(e + √(uW)))                              (2)

for ordinary calls in the correction, in addition to the dense
batch bill. The algorithm always recovers the exact repeated-key
answer. A small error only bounds its cost.

Suppose on every ordinary instance we can spend expected O(n)
comparisons to assign each label a proxy key from at most αn of
the original keys (public sentinels also allowed), breaking ties
publicly. Assume for all sufficiently large n:

* The proxy optimum differs from the true optimum in at most n/32
  expected membership bits.
* We can give a signed fit for the grouped proxy rank with W ≤ Cn
  and E e ≤ ηn.

For any fixed C it suffices that α and η be sufficiently small
positive constants depending on C. Indeed first choose t large in
(2), then α and η small. The expected total ordinary volume including
the dense batch is at most n/8, since √α log(2+(1+C)/α) tends to
zero. All overhead is O(n). Finally repair the proxy answer on the
original instance by [one square](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
at rate 1/4. This pays at most n/2 + 6(n/32) in expected child size.
Together the volume is at most 13n/16. Use fresh coins in each
recursive ordinary solve. Conditional on a call, its mathematically
correct subanswers determine the later requests. Expected total
volume therefore sums geometrically, even if some individual requests
are larger than the parent. Sort below the fixed cutoff. This gives
expected linear comparisons on every input under the hypothesis.

For example [sampled predecessors](../packets/UNSORTED_ANCHORS.md) give the first
bullet from a sufficiently small **constant** bound on expected batch
gain divided by n. Sample ⌊αn/2⌋ keys and use one sentinel. Take j
large enough to make exp(−α(j+1)/3) ≤ 1/128, then require
j E D ≤ n/128. The two bullets must hold for the same grouping.
We have no universal construction achieving this.

### What would refute a cheap fit?

Use the stronger linear budget Σ |a_j| rank(j) ≤ Cn, sufficient
since it upper bounds W. For a fixed public set of possible orders,
a fit of error ≤ ηn on **each** exists exactly when every joint law
of a possible order π and a vector z of signs with E z = 0 satisfies

    E ⟨z, Δ_π f⟩ ≤ ηn + Cn max_j |E ⟨z, Δ_π r_j⟩| / rank(j).     (3)

The maximum runs over all positive-rank matroids on the u keys.
Indeed express the worst ℓ₁ error as a maximum over orders and
signs. Linear programming duality gives a distribution over these
tests. The free modular vector forces E z = 0 and the weighted ℓ₁
ball gives the displayed maximum. All tables are finite and rational
bounds admit rational fits. Thus it would suffice to correlate
with a single ordinary greedy answer whenever signed tests detect
substantial changes of the grouped increments. The test law may
correlate signs and orders arbitrarily. Failure of (3) only rules
out the stronger budget on that grouping.

## Why allow negative terms?

On a centre c and at least three leaves L, let U_k(S)=min(k,|S|)
and define

    f(S) = U₂(S) + U₁(S) + U₂(S ∩ L) − U₁(S ∩ L).

Singletons have rank two. Centre-leaf pairs have rank three and
leaf pairs and all larger sets rank four. These values are monotone
submodular by diminishing returns, so the symmetric construction
realises f with two copies per key. The signed cost is six.

No positive combination of matroid ranks equals f. For any rank r
write d(i,j)=r(i)+r(j)−r({i,j}). On three leaves the sum of the
three centre-leaf deficits is at most r(c) plus the sum of the three
leaf-leaf deficits. Indeed in an ordinary matroid a deficit means
parallel nonloops. Any two leaves parallel to the centre are parallel
to one another. The inequality survives nonnegative combinations,
whereas f gives 3 > 2. This separation concerns positive sums alone,
without a free modular offset. To exclude positive sums **even with**
an offset, note that every key has last marginal zero in f. Each
positive sum has nonnegative last marginals, so the offset would
have to be nonpositive. Subtracting those last marginals from each
ordinary rank just turns coloops into loops. This would give a
positive representation without the offset, already excluded.

[Lean](../../LinearMatroid/SignedSketch.lean) proves the signed second
moment calculation, the arithmetic of the parallelism inequality
and the last shrinkage estimate. The remaining reductions, LP dual
and asymptotic estimates are written proofs. The [finite check](../../scripts/check_signed_sketch.py)
enumerates the 68 labelled four-key matroids and exercises signed
coin rounding on every order of the four-key example.
