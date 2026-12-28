# How much can two extra releases reveal?

**[One projection predicts many](CROSS_RELEASE.md).** One training
solve and the two-row search miss at most a cubic fraction of the
union rank in expectation at small test bias. A common filter charges
for total misses across a random partition of the rows.

Fix any rank-q matroid, a reference basis B and a strict cheap-first
order. Independently release each row of B with probability p in (0,1).
Call the released set S. Let F(S) be the free greedy winners after
contracting B − S, with all outsiders available. Define

    H(S) = union of F(S ∪ J) over all J ⊆ B of size at most two.

These are all genuine global winners. Once we have F(S), computing
**all of H(S)** takes expected linear additional comparisons by
[batched anchor search](TABLE_ROUTE.md). This gives a way to use
three-row witnesses without computing the entire three-row union.
Every such witness touching S is covered.

**Theorem.** Put r = pq. For independent S,T let I = E |F(S) ∩ F(T)|
and W = E |H(S)|. Then

    (2+p)² r² ≤ 16 I W.                                        (1)

There is also a prediction result. Draw K independent samples Sᵢ,
take the union U of H(Sᵢ), then consider an independent fresh T.

    E |F(T) − U| ≤ r ((1−p)/3 + 4/(3√(2K+1))).                  (2)

For instance K = 200 captures at least 60% of the expected fresh
answer. The algorithm need never compute that fresh answer. It
**does** need to solve the K original projections. This is a bound
on reuse, without a claim that these solves pay for themselves.

Everything holds for each fixed weight order. The gain over the
[one-release argument](RELEASE_OVERLAP.md) comes from controlling the
second level of the expansion of a Boolean function on independent
coins. That is why it matters that pair searches are now linear.

## Getting the reports

As S grows, F(S) only grows. Releasing contractions shrinks greedy
predecessor sets for all old candidates. Also |F(S)| = |S|. In
particular F(S) is contained in every F(S ∪ J) above.

Contract **the computed winners F(S)** in the original matroid.
The still frozen rows B − S form a basis there. Run the two-row
algorithm with these rows as the reference basis and with all
remaining elements as candidates. Its projection on J ⊆ B − S
returns exactly F(S ∪ J) − F(S). Indeed contracting winners of an
optimum preserves all other decisions. This follows by restricting
the optimisation to bases containing those winners, with the same
tie rule. Adjoin F(S) to the union. There is no requirement to learn
which pair returned which answer.

## The per-label inequality

Fix x. Let f(S) indicate membership in F(S), μ = E f and
h = Pr[x ∈ H(S)]. Write Dᵢ f for the value with coin i forced on
minus the value with it forced off. Define

    s = 1−p,   dᵢ = E Dᵢ f,   e = ps ∑ᵢ dᵢ.

The derivative is Boolean by monotonicity. We prove

    3μ ≤ e + 4μ√h.                                              (3)

The following argument works for any monotone Boolean event and its
enlargement by up to two extra on-bits.

Use the orthonormal product basis of the centred coins
(Xᵢ−p)/√(ps), including the empty product. Write Lⱼ for the sum of
squared coefficients at degree j. Then

    μ(1−μ) = ∑_{j≥1} Lⱼ,    e = ∑_{j≥1} j Lⱼ.

Indeed taking Dᵢ removes factor i and divides its coefficient by
√(ps), killing terms without i. Use Parseval and (Dᵢ f)² = Dᵢ f.
Consequently

    3μ(1−μ) ≤ e + 2L₁ + L₂.

Since Dᵢ f ≤ f(S+i) ≤ 1[x ∈ H(S)], each dᵢ ≤ h and
L₁ = ps ∑ dᵢ² ≤ he.

### Bounding L₂ by looking at one derivative at a time

Fix i, put g = Dᵢ f, d = E g and write its degree-one projection as

    P = ∑_{j≠i} cⱼ (Xⱼ−p),    cⱼ = E Dⱼ g,    A = E P² = E gP.

Pointwise |Dⱼ g| ≤ f(S+i+j). If the latter is zero the entire
two-dimensional face is zero. Otherwise the difference of two
Boolean derivatives has magnitude at most one. Thus |cⱼ| ≤ h.

The independent centred summands of P have absolute value at most h.
Their variances sum to A and each fourth moment is at most h² times
its variance. In the fourth power expansion only single fourth powers
and pairs of squares survive. Hence

    E P⁴ ≤ 3A² + h² A.
    A⁴ ≤ d³ E P⁴                       by Hölder and Boolean g.

When A > 0, put u = A/d and divide to get u³ ≤ 3du + h².
If u ≤ h then u² ≤ h. Otherwise d ≤ h and h² ≤ hu give u² ≤ 4h.
In all cases A ≤ 2√h d.

Summing ps A over i counts each squared degree-two coefficient of f
twice. Thus L₂ ≤ √h e. This calculation is uniform as p tends to
zero. A fourth moment bound on arbitrary normalised biased coins
alone would lose that uniformity.

### Summing over labels

Put t = √h. We have 3μ(1−μ) ≤ (1+t+2t²)e. Since μ ≤ h and

    3(1−t²) − (3−4t)(1+t+2t²) = t(1−5t+8t²) ≥ 0,

this proves (3). Each row flip adds exactly one winner, so across
labels ∑ e = psq = sr. Also ∑ μ = r, ∑ μ² = I and ∑ h = W.
Summing (3) gives (2+p)r ≤ 4∑ μ√h ≤ 4√(I W), proving (1).

For (2), multiply (3) by (1−h)^K before summing. The left side is
three times the expected number missed. The energy term is at most
sr. Use √h (1−h)^K ≤ 1/√(2K+1), since (2K+1)h(1−h)^(2K)
is the probability of exactly one hit in 2K+1 independent trials.

There is a related deterministic description for analysis. On labels
with h ≤ 1/64, inequality (3) implies 5μ/2 ≤ e. Thus **at least
three fifths** of the expected mass of F(S) lies on labels with
h > 1/64. There are at most 64W such labels. Their identities
depend on the hidden order.

## A sufficient condition for arbitrary matroids

Take any fixed positive integer a, p = 2^(−a), L = a+1. Suppose
on every input partitioned into two supplied bases of size q we
can choose B in expected O(q) comparisons with

    E I ≤ r/(16L),       r = pq.

The outer expectation allows random B. Use the same B for both
samples in I. Then **exact optimisation takes expected linear
comparisons for arbitrary matroids**. This relaxes the earlier
sufficient overlap bound r/(192L). It does not establish that a
suitable B can always be found.

Indeed average the unsquared inequality for (1) and use Cauchy
again. Equivalently 4μ√h ≤ 16L μ² + h/(4L) termwise. We obtain
E W ≥ 4Lr. The [nested filtering calculation](RELEASE_OVERLAP.md#paying-for-the-exact-projection)
computes F(S) with expected recursive volume at most 2Lr and
expected O(q) local comparisons. The pair search adds O(q) expected
comparisons and no recursive optimisation calls. Thus expected
recursive volume is at most half the expected number of certified
decisions. The [two-basis reduction](PARTIAL_STEP.md) and the same
geometric accounting give the claim.

A uniform matroid with all outsiders cheaper than the reference
basis still defeats the arbitrary choice of B. The answer to each
projection is the cheapest |S| outsiders, and the pair extension
adds at most two. The open issue is choosing B or exploiting this
kind of concentration.

## Verification

[PairEnergy.lean](../../LinearMatroid/PairEnergy.lean) checks the spectral
inequality on coefficient lists, the fourth moment recurrence,
the mixed difference bound, the normalised derivative inequality,
absorption and threshold arithmetic. The product expansion,
probability arguments and algorithmic composition are written proofs.

Run `python3 -B scripts/check_pair_energy.py` to test the projection identity
using the actual table routine and to check the moments by exact
enumeration of the release coins on small binary matroids.
