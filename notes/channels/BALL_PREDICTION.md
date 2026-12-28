# Use balls of nearby mask bits to predict winners

This improves the [fourth-power lemma](MASK_SCALE.md). The current
[general bound](BATCH_VARIANCE.md) uses [amplified masks](MASK_UNION.md)
to remove the logarithmic loss below. As before let A be
the cheaper half of m labels, G the minimum basis, θ=H(A)/m>0
and g the sum of expected squared changes in winner probabilities
on learning A. Set δ=1/64 and B=log₂(2/θ).

**Lemma.** If g ≤ c m θ³/B⁵ for a sufficiently small absolute c,
using O(m B) comparisons we may choose between

* an exact split into the two half minors,
* predictions for u labels with conditional mean error at most δu
  including the displacement of the exact residual answer.

The conditioning is on the state selecting the second operation,
before the local comparisons. With u=0 in the first case,
E u ≥ Ω(m θ^(3/2)/B²).

## 1. Predict at one scale and history

Use the [information tree](MASK_SCALE.md#2-find-one-scale-by-the-chain-rule)
with scales ρ=2^(−j), b=j+1. In a fixed history let P be the list
of labels successively appended while the mean error of guessing
their bit given earlier bits exceeds ρ/2. Its entropy per ground
label is η. For η=0 do nothing. Otherwise group its positions by
dyadic Bayes error β ≤ error < 2β, starting at β=ρ/2. A band of
N positions contributes at most C b β N entropy by the chain rule
and binary entropy bound. Some band therefore satisfies

    β N ≥ c₀ ηm (ρ/β)^(1/3) / b,                              (1)

since the weights (ρ/β)^(1/3) sum to an absolute constant.
Two positions in the band have disagreement probability at least β
by copying the earlier bit. Use their labels as centres. Set

    d₀ = 2m/N,      R = κ β/√d₀.

Use κ from [count fluctuations](COUNT_NOISE.md#integrated-prices)
with τ=δ/192, decreased if necessary to be below 1/8. The maximum
balls of radius R are disjoint. Discard those of size greater than
d₀, keeping at least N/2. The Bayes errors q_D given only preceding
retained centre bits are still at least β. The integrated prices
in that note satisfy aᵢ ≤ 1 and

    W = ∑ aᵢ ≥ βN/2,    RW ≥ Ω(m √ρ (η/b)^(3/2)).              (2)

Indeed RW ≥ Ω(√β (βN)^(3/2)/√m), so (1) gives (2).

Use the [score windows](SCORE_WINDOWS.md) with width wᵢ=R aᵢ/(4C_τ)
for each label, taking C_τ≥1. Signs are common to each maximum
ball, and labels outside have width zero. Inequality (5) in the
count proof gives for the score-maximising basis H at any signs,
with f as in that proof,

    score(H)−score(G) ≤ 5f(G)/4 + τ R W/(4C_τ).

The active-minor cut argument works unchanged with the maximum
balls as blocks. At a height z it uses only that each block receives
one sign. Consequently the integrated error is at most 12 times
the displayed upper bound. Take a separate uniform grid offset
for each positive-price label, of spacing 2wᵢ. At the unique active
height on that grid keep just that label's prediction. Fragments
can now overlap, but sorting the whole maximum ball once answers
all local comparisons for it. The mean weighted error is at most

    30 C_τ s/R + 6τ W,

where s=E f(G) in the current history. Fix offsets attaining this
bound. Call the history good if

    s ≤ c₁ m √ρ (η/b)^(3/2).                                  (3)

For c₁ sufficiently small the weighted error is then ≤ δ W/8.
Keep all positive-price labels with mean error at most δ/2. The
discarded price is at most W/4, so u ≥ W/2. The [one-fixing
argument](SCORE_WINDOWS.md#a-sharper-consequence-for-arbitrary-matroids)
at most doubles the expected error after solving the residual minor
exactly.

## 2. Pay for the bad histories across scales

Use the first J=⌈(3/2) B⌉+C₂ levels starting at zero. The entropy
remaining per label after them is at most H₂(2^(−J)) ≤ θ/4 for
an absolute C₂. Thus ∑_{j<J} E η ≥ 3θ/4.

Write sⱼ for the conditional slack at level j. We claim

    ∑_{j<J} (E sⱼ)² / ρⱼ ≤ C₃ m g.                             (4)

Let ΔAₗ and ΔGₗ denote the changes in the two vectors of conditional
membership probabilities upon revealing list l. Append a final
reveal of all A at l=J. Put gₗ=E ‖ΔGₗ‖². Orthogonality of successive
conditional expectation differences gives ∑ gₗ=g. Also
E ‖ΔAₗ‖² ≤ mρₗ by the preceding list's Bayes error bound, including
the final step. Since |A ∩ G|=rank(A), the mean conditional slack
is the sum of the remaining same-level covariances. Thus

    E sⱼ = ∑_{l≥j} E ⟨ΔAₗ,ΔGₗ⟩,
    E sⱼ / √ρⱼ ≤ √m ∑_{l≥j} 2^((j−l)/2) √gₗ.

Take the Euclidean norm over j and sum the geometric series of
shifted vectors by the triangle inequality. This proves (4).

By (3) and concavity the bad histories contribute to E η at level j
at most C₄ bⱼ (E sⱼ/(m√ρⱼ))^(2/3). Summing by Hölder and (4)
bounds their total contribution by

    C₅ (∑_{j<J} bⱼ^(3/2))^(2/3) (g/m)^(1/3)
        ≤ C₆ B^(5/3) (g/m)^(1/3) ≤ θ/4.

Choose a fixed j<J carrying at least θ/(2J) expected good entropy
per label. Drop histories with η < θ/(4J). In each remaining good
history (1) and (2) give u ≥ Ω(m η ρ^(1/3)/b). Since ρ≥Ω(θ^(3/2)),
the claimed expected size follows. Also d₀ ≤ O(B²/θ^(3/2)) there,
so sorting the disjoint balls costs O(m B).

Learn A once by selection. Use only its history up to the chosen
level to decide whether to predict. In accepted histories ignore
the rest of A when predicting and choosing residual solvers. In
all other histories use A to split exactly. All laws and the choice
of level can be computed before the weight comparisons.
