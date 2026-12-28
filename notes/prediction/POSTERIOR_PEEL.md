# Ignore the unlikely winners

It suffices to work on two supplied bases. Fix **any prior** on strict
orders. Make an experiment costing expected O(n) comparisons under
this prior, possibly using the prior itself. Let P be its transcript
including private randomness. Write

    S = {y : Pr[y wins | P] ≤ 1/13}.

Delete S. Give every label of S credit automatically. Give each
remaining x credit if it would have a short winning proof after
deleting at most k further labels of its choice, relative to P.
Use the [hidden deletion test](../lower-bounds/HIDDEN_PEEL.md), allowing all labels
as comparison endpoints. The test depends on the true order.

**Sufficient condition for exact Las Vegas linear comparisons.** For
every two-base matroid and every prior, there is such an experiment
with E g ≥ δn, where g counts credits. The cost constant, proof
length d, exception budget k and δ > 0 must be uniform. The experiment
can choose the reversed dual at its leaf, computing S in that direction.

In particular a hidden exception set T of any size is affordable if

    Σ_{y in T} Pr[y wins | P] ≤ k/13.

At most k of its members survive. Evaluate each marginal **before**
learning T. Conditioning on the actual choice of T would be a different
test. Indeed the realised order may make every label of T win. The
argument below charges a single public set S, regardless of how the
hidden sets were chosen.

## Paying once

More generally choose any P-measurable S satisfying
13 E|S ∩ G| ≤ E|S|, even just on average over transcripts, where G is
the optimum in the chosen direction. It need not come from a threshold.

Start the D = k+1 rounds of [hidden peeling](../lower-bounds/HIDDEN_PEEL.md#move-the-target)
after deleting S. Put s = |S| and h₀ = 0. Count only the subsequent
removals in h, so hᵢ₊₁ = hᵢ + wᵢ. Maximise the observable quantity

    z = max(5s, maxᵢ (5wᵢ − 64hᵢ)).

For the first option predict S as losers. For a round predict its
output as winners. For u surviving credits we have E u ≤ Dεn and

    g ≤ s + h_D + u,        5hᵢ + z ≤ 14ⁱ z,
    5g ≤ (1 + 14ᴰ) z + 5u.

The induction uses 5wᵢ ≤ 64hᵢ + z. In either case the true score
(number of predictions less 64/5 per mistake), multiplied by five,
is at least

    z − 64 |S ∩ G| − 64 Σᵢ eᵢ,

where eᵢ counts errors in round i on its restriction. This follows
from restoration for the round option and holds directly for S.
Crucially the same initial loss appears whichever option wins.
We need no calibration conditional on that choice. Since E z ≥ 5 E s,
the initial loss costs at most 64/65 of E z. Thus the expected score
is at least

    (E g − Dεn) / (65 (1 + 14ᴰ)) − (64/5) Dεn.

Choose a sufficiently small constant ε to obtain c n for fixed c > 0.
The comparison bill is expected O(n) by conditioning on P. All bounds
include the experiment itself in the cost.

## Removing the prior and the polarity restriction

Let C n bound expected cost, C ≥ 1. Apply finite minimax to score
minus c/(2C) times comparisons. Every prior admits expected payoff
at least c n/2. Prune repeated comparisons and complete unreachable
branches arbitrarily, as in [posterior experiments](POSTERIOR.md).
The resulting mixture has expected score at least c n/2 on **each**
order and expected cost at most 2C n/c since score is at most n.

Use the [partial version of shared padding](../structure/SHARED_PADDING.md#counting-bases)
with t fixed large enough that (c/2)(t+4) > 4. It accepts either sign
and abstentions. Only 8n dummy labels can contribute to the score on
2(t+4)n labels. A uniform middle copy transfers the surplus to arbitrary
matroids. Prediction followed by thinned repair gives exact optimisation.
This also removes the all-matroids qualification for the worst-case
price test in HIDDEN_PEEL. Its price bounds the sum of posterior
marginals for each fixed set, so one can increase k by a factor of 13.

[Lean](../../LinearMatroid/HiddenPeel.lean) checks the growth inequality
and absorption of the initial charge after clearing denominators.
The probabilistic and minimax steps are written arguments. The missing
step for arbitrary matroids is producing the credits.
