# One binary matroid switches between all cube pairings

[Matched switches](MATCHED_CUBE.md) preserve the instability even at exact fixed points of the steep sampling rule.

**A counterexample to uniform stability.** In the
[restriction game](STEEP_RATES.md#a-game-on-a-single-matroid)
we have R(T) ≥ 1/4 for every T. Even nonadaptive product
restrictions with all rates in [0.22,0.99] achieve more than 0.18.
The ground set is the union of two disjoint bases of one binary
matroid. In the posterior version one comparison per round can
move the current survival forecasts by more than 0.18n in expected
total absolute distance, for T consecutive rounds.

In this example the full optimum is public under the prior.
Large changes in sample forecasts need have nothing to do with
the difficulty of the original optimisation.

## The switch

Take m = 2^T and index the coordinates of a binary vector space
by the subsets x of [T]. There are n = 2m labels.

* The data labels are the unit vectors eₓ.
* The controls are the vectors vₐ with entry 1 at x if A ⊆ x
  and 0 otherwise.

The controls form a basis by triangularity. Fix j and select the
m/2 controls with j absent from A. Their span consists **exactly**
of the vectors constant on each j-edge of the Boolean cube. Indeed
each selected control has this property and the dimensions agree.

Take these controls first and then all data labels. Modulo the
controls, the endpoints of each j-edge are parallel, since their
sum is constant along every such edge. Different edges are
independent in the quotient, since a vector supported on at most
one endpoint per edge can be constant along edges only if zero.
Thus greedy on the data takes the earlier member of every pair.

[Lean](../../LinearMatroid/RateCube.lean) checks the linearity and
involution of the binary subset transform and the exact kernel
identity. Splitting a coefficient vector at the first coordinate
gives the transform (a,b) ↦ (Za,Za+Zb), which is precisely the
upper-set expansion above. The game and probability arguments
below are written proofs.

## Fitting the flips

Request the restriction above for j = 1,…,T. At data label x
announce sign +1 when j belongs to x and −1 otherwise. Use +1
on every control. Once all flips are known, let w contain exactly
the positive coordinates. Use one order with all controls first
in public order, followed by data in increasing Hamming distance
from w with public tie breaks.

Every j-edge now favours the endpoint with sign σⱼ. Thus the
data score m/2 in each round. The controls give expected score
zero since their contribution before the flip is fixed. This gives
nT/4. All sets and signs were specified before the first flip.

## Independent sampling with noise

Use rate 0.99 on the intended restriction and 0.22 on the remaining
controls. First include the unwanted sampled controls. Each additional
control can remove at most one data winner, so the expected data score
drops by at most 0.22m/2. Then delete the missing intended labels.
Deleting one label changes at most two greedy bits, costing at most
two units. The control contribution still has expectation zero.
The expected score per round is at least

    m/2 − 0.22m/2 − 2 · 0.01 · 3m/2 = 0.36m = 0.18n.

In fact the inequality is strict. On the event that all data and
all controls are present the data score is zero. If just one data
label is then deleted, the score stays zero, strictly better than
the charged loss. This event has positive probability. The same
construction also works with the upper rate raised closer to one.

## One comparison moves many forecasts

Take w uniform and the order above as the prior. At round j the
single comparison of the data labels ∅ and {j} reads σⱼ. Let q,q'
denote the vectors of posterior survival probabilities at that
round's product rates immediately before and after the comparison.
Write sₓ for the announced data sign. Since σⱼ is independent
of the previous bits, and own inclusion is independent of survival,

    0.99 E Σₓ σⱼ sₓ (qₓ'−qₓ) = expected data score > 0.18n.

Consequently E ‖q'−q‖₁ > 0.18n in each round. No sample answer
or actual sample draw is required. The same latent bits could
also be repeated across disjoint copies of the construction.

This explains a limitation of [the game reduction](STEEP_RATES.md).
It dropped the condition that the rates match the current posterior.
Every control has survival probability one at **every** rate vector
under this prior, since the controls are independent and always
come first. A matched rule would put all controls at the same high
rate. It cannot implement these switches. Moreover all the hidden
bits can be learned in T comparisons before starting. Neither
arbitrary preliminary learning nor the matched-rate condition
can be ignored in interpreting this negative result.
