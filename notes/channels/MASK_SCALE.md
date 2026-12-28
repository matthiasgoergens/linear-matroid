# Use the variance of the mask as well as the variance of the answer

This gives the earlier three-quarter power bound. The [ball lemma](BALL_PREDICTION.md)
improves the power in the [current bound](BATCH_VARIANCE.md).
Entropies use base two. In a known prior on strict orders of m labels,
let G be the minimum basis and A the cheaper half by count. Write

    θ = H(A)/m > 0,    g = ∑ᵢ E (Pr[i ∈ G | A] − Pr[i ∈ G])².

**Lemma.** Fix δ=1/64. If g ≤ c m θ⁴ for a sufficiently small absolute c,
we can spend O(m) comparisons to choose between two operations.

* Split exactly into the two ordinary half minors.
* Predict membership on a set of u labels using blocks of size
  O(θ^(−3/2)), at additional sorting cost O(u log(2/θ)).
  Freeze those predictions and leave one ordinary residual minor.

Count u as zero in the first case. Then E u ≥ Ω(m θ^(3/2)).
In the second case the expected number of wrong bits, including the
change from the true residual answer to the exact minor optimum, is
at most δu conditional on the state choosing that case. The state
does not yet contain the small-block comparison results.

A mask bit might almost always be zero. Or it might usually agree
with a previous bit. We use the first to tighten Cauchy–Schwarz and
the second to compress a list of hard-to-forecast bits.

## 1. Forecast only pure components

Work under any fixed conditional law and fix a scale 0 < ρ ≤ 1.
Choose a public list P by appending any label whose optimal prediction
error given the preceding list's bits exceeds ρ/2, until none remains.
Use mean error over those bits, so this is a deterministic list from
the law. Put η=H(A restricted to P)/m and b=log₂(2/ρ). Assume η>0.
The length is at most ηm/ρ, since binary entropy is at least twice
Bayes error.

Take t=αη/b for a sufficiently small absolute α. As in the
[mask lemma](SHARP_MASK.md), connect labels with disagreement probability
less than t and choose a spanning tree of each component D. For each
component meeting P choose a representative in P. In public order
record just one symbol per such component

* 0 or 1 on a constant component, giving its bit,
* a skip symbol on a mixed component.

Let q_D be the skip probability and r_D the least probability of
a wrong guess on a **pure** component given the previous symbols.
A skip costs zero even if the guess would have been wrong on the
representative. These are unconditional probabilities within the
current law. Set a_D=r_D/|D|, with price zero on untouched components.

**Claim.** ∑ r_D ≥ tm. First ∑ q_D ≤ tm by the spanning trees.
Encode the symbols using skip flags and mistake flags of the optimal
rules, with zero mistakes on skips. On skips also give the representative
bit. This costs at most ∑ [H₂(q_D)+H₂(r_D)+q_D] bits of entropy.
Recover all remaining P bits by starting at each representative and
visiting listed labels in order of first visit on a depth-first walk
of its tree. Give the XOR of successive listed bits. The sum of
disagreement probabilities for these transitions is at most 2tm,
since the walks use each tree edge at most twice.

If ∑ r_D < tm, all three flag lists together have at most 3ηm/ρ
positions and expected weight at most 4tm. By concavity their total
entropy is bounded by 4tm log₂(3eη/(4ρt)), where e is Euler's number.
Indeed x log₂(eN/x) increases up to x=N, so after increasing N to
3ηm/ρ we can substitute 4tm for x. Adding tm for the representative
bits gives strictly less than ηm for small enough α, uniformly in
b ≥ 1. This contradicts recovery of the list.

**The same weighted count inequality holds at these prices.** In the
[interpolation proof](MASK_SWITCH.md#count-differences-pay-for-membership-differences)
use all components for independent resampling. For each interpolated
fractional basis visit just the tested components meeting P. On a skip
**leave the independent random subset in place**. This costs zero.
On a pure symbol force the whole component in or out. Predict the
cheaper choice. The predictor sees at most the earlier symbols, so its
probability of a charged mistake is at least r_D. As in the
[forecast proof](SHARP_MASK.md#3-reveal-mixed-components-exactly), the
two possible increments sum to at least 1/4, and the terminal potential
is at most rank(A) plus fractional mass outside A. Indeed every
unforced component, skipped or untested, still contributes at most
its selected cardinality outside A beyond rank(A). The resampling
law is independent of A. Thus the same integration proves

    ∑ a_D | |B ∩ D| − |C ∩ D| | ≤ 24 (f(B)+f(C))/t,

where f(B)=E[r(A)−|B ∩ A|] for a fixed basis B under this law.
This is the only price hypothesis in the [window theorem](SCORE_WINDOWS.md).

Write s=E r(A)−∑ Pr[i ∈ A] Pr[i ∈ G]. Fix grids with mean weighted
error ≤720s/t. Drop blocks of price below t/4 and blocks with mean
error per label greater than δ/2. If

    s ≤ δ m t² / 5760,                                         (1)

each exclusion loses at most tm/4 price. At least tm/2 remains.
Since a_D ≤ 1/(2|D|), this leaves at least tm labels in blocks of
size at most 2/t. The [one-fixing argument](SCORE_WINDOWS.md#a-sharper-consequence-for-arbitrary-matroids)
at most doubles their error including the residual change.

## 2. Find one scale by the chain rule

Build an information tree for analysis. At level j=0,1,... use
ρ=2^(−j), b=j+1. Within each history choose P by the rule above
and reveal exactly its bits. The list may be empty. At the start
of this level the mean sum of conditional bit variances of A is at
most mρ. For j=0 this is automatic. Otherwise at the previous level
every bit had Bayes error at most ρ after the list was revealed,
averaged within that parent. Variance is at most Bayes error.

Write η for the current list entropy per label, varying across
histories. By the chain rule ∑ⱼ E η = θ. Indeed the mean entropy
remaining at level j is at most m H₂(min(ρ,1/2)) by the same Bayes
error bound and concavity, and tends to zero. In particular

    E η ≤ C √ρ.

Choose one deterministic level with E η ≥ γ θ ρ^(1/8). Such a level
exists for any positive γ with γ ∑ⱼ 2^(−j/8) < 1. Consequently
ρ ≥ Ω(θ^(8/3)) on that level.

## 3. Charge the exceptional histories

At this level let pᵢ be the membership probability in G given the
history, and pᵢ' the one given A. Every history is a function of A.
The mean sum of squared differences between pᵢ' and pᵢ is at most
g by total variance. Write cᵢ for the conditional probability of
i ∈ A. Since the optimum fills A to rank, centring both factors gives

    E s = E ∑ᵢ (1[i ∈ A]−cᵢ)(pᵢ'−pᵢ) ≤ √(mρ g).

Here the outer expectation includes all histories at this level.
Histories violating (1) have η ≤ C₁ b √(s/m) by the definition
of t, for an absolute C₁. Their contribution to E η is at most

    C₁ b (ρ g/m)^(1/4) ≤ C₁ c^(1/4) θ b ρ^(1/4).

Since b ρ^(1/8) is bounded, choose c small enough to make this at
most γ θ ρ^(1/8)/4. Also discard histories with η below
γ θ ρ^(1/8)/4. The retained histories therefore contribute at least
γ θ ρ^(1/8)/2 to E η. On each of them

    t ≥ Ω(θ ρ^(1/8)/b) ≥ Ω(θ^(4/3)/log₂(2/θ)) ≥ Ω(θ^(3/2)).

Their contribution to E t has the same lower bound. Section 1 now
gives the claimed sizes and error allowance.

To implement the choice, select the median and partition once in
O(m) comparisons. Compute the chosen history from A without comparing
anything else. On retained histories ignore all extra information,
including the rest of A, when choosing the predictors and the residual
tree. On discarded histories split exactly using A. This distinction
keeps the conditional laws in the proof valid.

## Checks

[Lean](../../LinearMatroid/MaskScale.lean) verifies recovery from the two
flag streams and the forecast mistake bound from the potential
increments. It also checks the deferred error budget and final
contraction arithmetic. [Exact rational tests](../../scripts/check_mask_entropy.py)
leave skipped blocks random and check the terminal bound on every
mask of each small example. The entropy and scale arguments above
are written proofs.
