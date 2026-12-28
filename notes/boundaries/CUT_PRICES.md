# Random prices improve the fractional range bound

[Choosing the switch order](BATCH_BRIDGE.md) controls crossings on
several cuts. Two quotas force the square-root loss for uniform orders.

[Random displacement matchings](REPLAY_CUTS.md) replace the support
penalty by a square root of the local same-side competitor count.

[Predicting cut bits](CUT_DECODING.md) bounds the gain of every
independent batch by twice the mean count range of a random union
of colour classes of the possible-exchange graph.

[Sparse anchors](ANCHOR_ROUNDS.md) replace the comparison-height
factor by O(log³(2n)) with O(n) extra comparisons, using independent
moves to different gaps in the same batch.

In a [promotion cube](RANGE_CUBE.md) we have d independent minimal
labels that all lose in a legal order. Every subset can move to the
front. Switching label x on adds it and displaces a single old winner
y. The identity of y may depend on all the other switches.

Give m cuts Aⱼ nonnegative weights cⱼ covering these exchanges. For
every possible xy the weights of the cuts separating them must sum
to at least one. Let Rⱼ be the range of the winner count in Aⱼ over
compatible orders. Write C = Σ cⱼ and K = Σ cⱼ Rⱼ. Discard zero-range
cuts since they never separate a possible exchange. Then C ≤ K.

**Theorem.** In addition to the [fair-bit bound](RANGE_CUBE.md)
d ≤ K², we have

    d ≤ K √m,
    d = O(K √(C log(2+K))) = O(K^(3/2) √log(2+K)).

There is no dependence on the number of cuts in the second bound.
For example, if a random cut separates each possible exchange with
probability at least δ and has mean range r, the second bound is

    O((r/δ) √(log(2+r/δ) / δ)).

The first inequality also works with m replaced by s if each x can
designate at most s cuts which alone cover all its possible
displacements with their given weights.

For a transcript of height h take any fixed legal ordering by levels
and use its greedy answer as a prediction. As in the [level argument](RANGE_CUBE.md#a-stronger-one-step-statement),
the new winners at each step satisfy the theorem. Thus the error
bound improves from h K² to the sum of the best bounds at the h
steps. In particular, a preparation on each minor costing expected
linear comparisons with expected

    h K √(C log(2+K)) = o(n)

uniformly over inputs suffices for [exact expected linear optimisation](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
Below a fixed size sort directly. The existence of such a preparation
is open. All price randomness below is for the proof. The prediction
uses no random prices and learns no extra weight comparisons.

## How a cut sees an exchange

Let Yⱼ(S) be its winner count when the switches in S are on. Write
sⱼₓ = +1 if x belongs to Aⱼ and −1 otherwise. At every cube edge,

    sⱼₓ (Yⱼ(S+x) − Yⱼ(S)) = 1[cut j separates x from its displaced y].

The key is to evaluate **all cuts on the same edge** for each x.
Choosing switches by independent fair bits costs a square root of
the number of switches in the estimate for a cut. We instead use
one price per cut and pay a square root of the number of prices.

## Gaussian proof with constant one

The statement is trivial for d = 0. Give each x the vector vₓ whose
jth entry is sⱼₓ on its designated cuts and zero elsewhere. Use all
cuts by default. Append a private coordinate of size ε > 0 for each
x, zero for everyone else. Thus no two vectors are proportional.
Draw a standard normal vector g and switch x on when vₓ·g > 0.
Write Yⱼ for the resulting count. Since its range is at most Rⱼ,

    √(2π) E[gⱼ Yⱼ] ≤ Rⱼ.

Indeed subtract the minimum and integrate only over the positive
half of gⱼ. For each x let gˣ be a standard normal on the hyperplane
perpendicular to vₓ, and let Sₓ be the switches other than x that
are positive there. We claim

    √(2π) E[gⱼ Yⱼ]
      = Σₓ (vₓⱼ / ‖vₓ‖) E[Yⱼ(Sₓ+x) − Yⱼ(Sₓ)].                (1)

To see this, fix all coordinates except j. Along that line the count
is a step function. Integrating against t times the standard normal
density gives the sum of jumps times the density at the jumps, since
the derivative of the density is −t times itself. A zero coefficient
gives no jump, and simultaneous jumps occur on a null set by the
private coordinates. The sign of each jump is the sign of vₓⱼ times
the on-minus-off difference. For vₓⱼ nonzero, the hyperplane is a
graph over the other coordinates with surface area factor ‖vₓ‖/|vₓⱼ|.
On it the full Gaussian density equals the intrinsic Gaussian density
divided by √(2π). Integrating the jump over the other coordinates now
gives (1), including its sign.

Crucially Sₓ has the same law for every j. Weight (1) by cⱼ and sum.
For each x and each realisation of Sₓ the designated cuts pay at
least one for the actual displacement. Thus

    K ≥ Σₓ 1/‖vₓ‖ ≥ d / √(s + ε²).

Let ε decrease to zero. This proof even allows arbitrary real
coefficients vₓⱼ before adjoining the private coordinates, provided
Σⱼ cⱼ vₓⱼ (1[x ∈ Aⱼ] − 1[y ∈ Aⱼ]) ≥ 1 for each possible xy.
Then the first inequality above holds with the corresponding norms.

## A finite version within a constant factor

Here use all m cuts. Take N = 4d, b = ⌈√m⌉ and independent uniform
integer prices zⱼ from −N to N. Number the switches from 1 to d and
give switch x score

    aₓ = x + Σⱼ sⱼₓ zⱼ.

Call x good when its score is unique and in [−3Nb,3Nb]. Each x
is good with probability at least 1/2. Equal sign vectors cannot
tie because of the offsets. For unequal vectors, fixing all prices
except one where they differ leaves at most one value giving a tie.
A union bound costs at most (d−1)/(2N+1). The centred sum has second
moment at most mN², so exceeding 2Nb in absolute value costs at most
1/4. The offsets fit within the remaining Nb.

At each integer threshold t in that interval, switch on scores
strictly above t. For each axis j look at the difference in Yⱼ
between prices z + eⱼ/2 and z − eⱼ/2. This is nonnegative because
switches inside the cut can only turn on and those outside can only
turn off. At t = aₓ for a good x, the two states differ only at x,
with the same other switches for every axis. Consequently the
weighted sum of these differences is at least one. Each good x
uses a distinct threshold.

For each j and t, fixing the other prices, consecutive half-steps
telescope over the 2N+1 integer prices. Their sum is at most Rⱼ.
Taking expectations and summing over thresholds yields

    d/2 ≤ (6Nb+1) K / (2N+1) ≤ 3b K.

This gives the same order of growth with elementary finite sums.

## Removing the support size

Assume d > 0, so C ≥ 1. There are at most d² pairs to cover on
this cube. The only labels ever displaced are the d original winners
missing at the all-on vertex, since old winners can only disappear.
Draw m' = ⌈32 C ln(2d)⌉ independent cuts with probabilities cⱼ/C.
Give each occurrence weight 2C/m'. For a fixed pair the hit count X
has mean μ ≥ m'/C. The probability X < m'/(2C) is at most exp(−μ/8).
Indeed Markov applied to 2^(−X) gives the bound
exp((ln 2 − 1)μ/2) using independence.

By a union bound failure probability is below 1/4. Expected weighted
cost is 2K, so cost above 4K has probability at most 1/2. Some sample
therefore covers all the required pairs and costs at most 4K. Apply
the first theorem to this sample and use d ≤ K² inside the logarithm.
The sample may depend on the unknown cube because it only proves an
inequality for the original cover. The algorithm never has to find it.

## Verification

[CutPrices.lean](../../LinearMatroid/CutPrices.lean) proves the signed
monotonicity of the promoted winner counts, the isolated threshold
identity, nonnegativity and telescoping for a whole price line, plus
the elementary collision and second-moment identities. It builds
on [RangeCube.lean](../../LinearMatroid/RangeCube.lean). The averaging
over the grid, Gaussian argument, sparsification and algorithmic
consequences are written proofs.

[scripts/check_cut_prices.py](../../scripts/check_cut_prices.py) exhausts the two-dimensional
grid for two binary examples. It checks the signed differences even
at multiple ties, isolated-threshold coverage, the good-event frequency
for each switch and the total price-line budget.
