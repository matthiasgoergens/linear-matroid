# Amplify rare bits before choosing neighbourhoods

This removes the logarithmic loss in [ball prediction](BALL_PREDICTION.md).
Let A be the cheaper half of m labels in a known order prior, G the
minimum basis, θ=H(A)/m>0, B=log₂(2/θ), and g the sum of expected
squared changes in winner probabilities upon learning A.

**Lemma.** If g ≤ c m θ³ for a sufficiently small absolute c, we can
spend O(m B) comparisons to choose between splitting exactly into
the two half minors and predicting u labels with mean error at most
δu including displacement of the exact residual answer, where δ=1/64.
The error bound is conditional on the state choosing prediction,
before the local comparisons. With u=0 on exact splits,

    E u ≥ Ω(m θ/B⁴).

The copies of masks used below are synthetic. We compute their law
from the prior. The only real selection is finding the original A.

## 1. Amplification even when uncertainty is concentrated on rare histories

In any fixed law suppose a bit has minority probability p in
[λ,2λ], with p ≤ 1/2. Call its minority outcome a hit. Given some
earlier information let Q be the conditional hit probability and
assume E min(Q,1−Q) ≥ β. Take

    k = max(1, ⌊1/(8λ)⌋)

independent copies, declaring a hit if any copy hits. Then
k ≥ 1/(16λ) and the new hit probability lies in [1/32,1/2].
Indeed for k ≥ 2 we have kp ≤ 1/4, and the probability of exactly
one hit is kp(1−p)^(k−1) ≥ kp/2. For k=1 use p ≥ λ > 1/16.

Even seeing the earlier information of **all** copies, the Bayes
error for the new bit is at least β/(64λ). To see this put
v=E Q(1−Q) ≥ β/2. By independence the expected conditional variance
of the new bit is

    (1−p)^k − (1−p−v)^k ≥ k v (1−p−v)^(k−1) ≥ k v/2.

The identity follows by taking the first two moments of the product
of conditional no-hit probabilities. The last bound uses v ≤ p
and Bernoulli's inequality when k ≥ 2. Variance bounds Bayes error
from below. This argument allows Q to be very large on rare histories.

## 2. The effective number of labels near a centre

Use the [information tree](MASK_SCALE.md#2-find-one-scale-by-the-chain-rule)
at level j, with ρ=2^(−j), b=j+1. Work in one fixed history. Write
w for the average minority probability across all m mask bits and
s=E rank(A)−∑ Pr[i ∈ A] Pr[i ∈ G] under this conditional law.

The public list P appends bits with mean Bayes error above ρ/2
given earlier listed bits. Write η=H(A restricted to P)/m. If η>0,
group the listed bits by their minority outcome, the dyadic interval
[λ,2λ) containing their minority probability and the dyadic interval
[β,2β) containing their Bayes error given earlier listed bits.

Here ρ/2 ≤ β ≤ λ ≤ 1/2. There are O(b²) groups. By the chain rule
and the bound O(bβ) on each conditional bit entropy, one group of
N positions satisfies

    βN/m ≥ Ω(η/b³).                                           (1)

For a group with rare ones take the union of k independent masks.
For rare zeros take the intersection. Call the result A*. The centre
bits in A* have Bayes error at least q=β/(64λ) given earlier centre
bits in A*, since those disclose at most the information in section 1.
In particular distinct centres have disagreement probability at least q.

For every fixed basis the slack of a union or intersection is bounded
by the sum of the two slacks, by submodularity and nonnegativity.
Averaging against an independent basis with the conditional law of G,
the new mean slack s* is at most k s ≤ s/λ.

Use disagreement distance for A*. Any label within distance 1/64
of a centre has hit probability between 1/64 and 33/64, with hit
defined by the group's chosen outcome. Its original probability
of that outcome is at least 1/(64k) by the union bound and at most
33/64. Its original minority probability is therefore at least λ/64.
There are at most 64mw/λ such labels.

Set d₀=128mw/(λN) and R=κ q/√d₀ with κ sufficiently small as in
[ball prediction](BALL_PREDICTION.md#1-predict-at-one-scale-and-history).
We have d₀≥1 since the centres themselves have minority probability
at least λ. The radius-R balls are disjoint and lie within the
neighbourhoods just counted. At least N/2 have size at most d₀.
Retain those balls. Removing centres cannot decrease the Bayes
errors of the retained bits.

## 3. Pay for the predictions

Apply [integrated prices](COUNT_NOISE.md#integrated-prices) to A*
with lower error bound q. Their total W satisfies

    W ≥ q N/2,      R W ≥ Ω(q² N / √d₀).

The [variable-width algorithm](BALL_PREDICTION.md#1-predict-at-one-scale-and-history)
only requires s* ≤ c₀ R W for an absolute c₀. It then keeps u ≥ W/2
labels and meets the error bound including the residual change.
It does not require that the synthetic mask itself be an order prefix.
Since

    λ R W ≥ Ω(m (βN/m)^(3/2) √(β/(λw))),

a sufficient condition by (1) is

    s ≤ c₁ m (η/b³)^(3/2) √(ρ/w).                             (2)

Call a history good if η>0 and (2) holds. In a good history
u ≥ Ω(m η/b³) and d₀ ≤ O(b³/η), using w ≤ 1 and β ≤ λ.

## 4. Sum across conditional laws

At level j we have E w ≤ ρ by the previous list's stopping rule.
The [centred slack estimate](MASK_SCALE.md#3-charge-the-exceptional-histories)
gives E s ≤ √(mρg). Thus by (2) and Hölder the bad histories contribute
at most

    C b³ (E s/m)^(2/3) (E w/ρ)^(1/3) ≤ C b³ ρ^(1/3) (g/m)^(1/3)

to E η. The coefficients sum to a finite constant over all levels.
Under the claimed cubic hypothesis this costs at most θ/4.

Use J=⌈2B⌉+C₂ levels, where the absolute constant C₂ makes the
remaining entropy per label at most H₂(2^(−J)) ≤ θ/4. By the chain
rule some fixed j<J carries at least θ/(2J) expected good entropy
per label. Discard histories with η < θ/(4J). The remaining good
histories give E u ≥ Ω(m θ/B⁴) and d₀ ≤ O(B⁴/θ). Therefore sorting
the disjoint balls costs O(m B). Learn A once, use just its history
up to level j in retained histories, and split exactly using A in
all others. This proves the lemma.

## Checks

[Lean](../../LinearMatroid/MaskUnion.lean) proves the power difference and
amplification bound for rational p,v,β,λ under the stated numerical
conditions on k. [Exact tests](../../scripts/check_mask_union.py) enumerate the
conditional histories for 432 laws and check both slack operations on
500 binary and Vámos examples. The probabilistic interpretation,
packing, entropy accounting and comparison analysis are written proofs.
