# One sorted sample and adaptive outsider tests

[Fractional probes](FRACTIONAL_PROBES.md) improve the approximate-list
condition below to ln L + k = O(n/log(2n)), deterministically.

[Sorted sample conflicts](CHAIN_CONFLICTS.md) give deterministic constant-fraction
prediction for log L = O(n/log n) with adaptive probes after sorting.

A sorted sample of density p used to [catch both ends](../sampling/SHARED_SAMPLE.md)
of a mistake pays p². We can keep the other end outside the sample
and test it against many candidates with the same comparison. This
pays **p**. It works on arbitrary matroids.

## Guarantee

Give the bases any initial distribution w, independently of the
algorithm's fresh coins. Fix the actual order, write G for its minimum
basis and h = ln(1/w(G)). Take 0 < p,τ ≤ 1 and integer T ≥ 1.
If w(G) > 0 we can output a basis H with

    E comparisons ≤ p n ⌈log₂ n⌉ + T + h/τ,
    E |H − G| ≤ (2/p) [nτ + (1+n/T) h].                       (1)

We need no access to h. Unweighted work can be exponential. A cap
on the comparison budget after sorting is useful when the promise
might fail. Give any answer at the cap or on exhausting the list.

For example, let ℓ = ⌈log₂ n⌉ and suppose a list of L bases contains G
with ln L ≤ C n/ℓ. Use uniform weights, T = n, τ = 1/ℓ and p = K/ℓ
for sufficiently large n. For smaller n just sort. The expected cost
is at most (K+1+C)n and the expected mistakes at most
2(1+2C)n/K. Thus **any fixed positive error fraction** is possible
in linear comparisons. The previous sufficient bound on ln L was
O(n/ℓ²). No certificate is required of this prediction.

## The thresholds

Sample A by independent p-coins and sort it. For each basis B and
outsider x, take the most expensive y in A ∩ B for which B−y+x
is a basis. If none exists, or x belongs to B, give x a dummy
threshold below all weights. All these thresholds and their relative
order are now free. Say B violates the test at x if x is cheaper
than its threshold. Let v(B) count its violated tests. G never violates.

**Witness lemma.** For each B and A,

    v(B) ≥ |A ∩ (B − G)|.                                       (2)

Contract B − A, retaining every outsider. Each sampled insider that
lost globally still loses since its rank test now conditions on a
superset of the cheaper labels. The remaining rank is |A ∩ B|, so
at least the right side of (2) distinct outsiders win here. Each
still wins if all *other* outsiders are deleted. With just one outsider
present, it wins exactly when it beats some exchangeable sampled
insider, by the fundamental circuit test. Loops never pass this test.

Equivalently, for a fixed x, start with B − A and add the sampled
insiders cheapest first. The step first spanning x gives exactly
the threshold, with a dummy if already spanned. This is the rank
form used in Lean.

## Spending comparisons

Maintain live candidates with their original weights. Repeat T times.

1. Save the current distribution normalised on live candidates.
2. Draw x uniformly from the n labels, with replacement.
3. In decreasing threshold order for x, find the shortest prefix
   carrying at least τ of the current live mass. Compare x to
   its final threshold. A dummy costs nothing.
4. If x is cheaper, discard that prefix and repeat step 3 for
   this same x. Otherwise end this round.

Finally choose one of the T saved distributions uniformly and draw H
from it. Saving before drawing x matters. A reservoir sample suffices.

The live mass stays at least w(G). Every successful discard decreases
its natural logarithm by at least τ, giving at most h/τ discards
across the entire run. Each round has at most one other comparison.

Let R be the fraction of the round's starting mass discarded in a
round. At its end less than τ of the remaining mass violates at x,
by minimality of the prefix, even for tied thresholds. Thus the
starting fraction violating at x is at most R+τ. Uniform x makes its
conditional expectation the saved distribution's mean v(B)/n.
Since ∑ R ≤ h by the same logarithmic decrease,

    E v(H) ≤ nτ + nh/T.                                         (3)

## Avoiding selection bias

H depends on the sample. For each fixed B write d(B) = |B−G|.
By (2) and independent sampling,

    E exp(p d(B)/2 − v(B)) ≤ exp(p d(B)/2) (1−p+p/e)^d(B) ≤ 1.

Take the w-weighted sum of these exponentials and call it Z.
Every saved distribution is pointwise at most exp(h) times w,
even after conditioning on the entire run before choosing H.
Hence E exp(p d(H)/2 − v(H)) ≤ exp(h) E Z ≤ exp(h).
Jensen and (3) give (1). In particular we never assume that a
surviving basis behaves like a fixed basis under sampling.

## Consequences for the general conjecture

* **Entropy.** Under any prior, take w to be the law of G. Averaging
  (1) replaces h by the entropy of the optimum in nats. In particular
  entropy O(n/log n) suffices for arbitrarily small expected error
  fraction with expected linear comparisons under this prior.
* **Approximate lists.** Expand each centre to all bases within k
  exchanges. The log of the list size increases by at most
  2k ln(en/k) for 1 ≤ k ≤ n/2, by counting two subsets of size k
  or less. Thus ln L + k ln(en/k) = O(n/log n) suffices. For example
  the radius can be of order n/(log n log log n). This expansion is
  purely combinatorial.
* **Occasional coverage.** For a list produced adaptively, use fresh
  coins and cap the post-sort phase at T + (ln L)/τ comparisons.
  On covered inputs the cap never binds. A constant probability
  of coverage gives a constant probability of small error by Markov.
  The [record-rate argument](RECORD_RATE.md) then applies exactly
  as for [shared sampling](../sampling/SHARED_SAMPLE.md). In particular,
  along a failing sequence of record priors the optimum entropy
  must be ω(n/log n). Otherwise the most likely exp(O(n/log n))
  answers cover at least half the probability by Markov on h.
* **Where sorting enters.** At h = Θ(n), (1) would still give linear
  probe cost at fixed τ, but the error term can be too large even
  at p = 1. There is a useful refinement for that endpoint. With
  p = 1, (2) gives d ≤ v *pointwise*, so (3) alone gives any
  desired error fraction by choosing τ small and T a sufficiently
  large multiple of n. The obstruction is preparing the threshold
  order. Sorting everything at this endpoint already solves the
  problem. A cheaper implementation must also account for how it
  identifies the candidates to discard.

## Checks

[Lean](../../LinearMatroid/ThresholdList.lean) proves monotonicity of the
rank test, safety under cheaper-basis span, (2), its rational
generating-function inequality, and the residual count in an equal-ticket
quantile scan. The weighted algorithm, expectations and consequences
above are written proofs. [The test](../../scripts/check_threshold_list.py) uses
literal basis exchanges and checks the count, coverage, survival
and comparison budget on small binary matroids.
