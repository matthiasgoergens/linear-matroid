# Pair both bases completely before seeing the weights

[Pairing after sorting disjoint lists](RIVAL_ENVELOPE.md) transfers unrestricted transport bounds to perfect matchings avoiding known comparisons, including O(√k) loss on k arbitrary chains.

[Permanent splits](IDEAL_SPLIT.md) give perfect opposite-shore pairings using only unknown comparisons with O(log³(2d)) loss on all ideals of any matroid.

[Log prices](LOG_PRICES.md) give the sharp Θ(√k) loss for perfect pairings across k chains and a block predictor with the same dependence on k.

Take any two bases B,C of any matroid. Write X = B minus C,
Y = C minus B and d = |X| = |Y| > 0. For a mask A define

    s(A) = 2 rank(A) − |B ∩ A| − |C ∩ A|.

**Theorem.** For every m from 1 through d there is one distribution
on size-m matchings between X and Y such that for every mask A,

    E # pairs split by A ≤ O(√ln(2d) · (1 + log₂(d/(d−m+1)))) s(A).

In particular one can choose a **perfect bipartite matching** with
expected splits O(log^(3/2)(2d)) times the slack, simultaneously
for all masks. The distribution uses no weight comparisons. The
old [one-scale bound](UNIVERSAL_PAIRS.md) gives a factor proportional
to m/(d−m+1) in place of the parenthesis. Use the better result
for small m. The known binary example forces Ω(√log d) at m=d.
Whether that suffices for perfect matchings is still open here.
[The scale barrier](SCALE_BARRIER.md) shows why optimising the
Gaussian mask variances alone cannot close this gap.

No representation is needed. The paired labels need not be feasible
exchanges. Nor is this a matching of inversions for two prescribed
orders. The cost controls how often the partners are separated by a
nearly tight mask.

## The point of several scales

For a law on masks, give a pair the distance equal to its probability
of separation. A matching at each threshold can use different partners.
Even if most edges can be made very short, extending that particular
matching to a perfect one may cost too much. Instead we pay for
several scales in a single random score experiment. The result
bounds the **total assignment cost** of one matching. A price for
each unused slot lets a partial matching skip the finest scales.

## Reduce to the positive slacks

By finite minimax, fix any law on masks and seek a matching whose
mean cost against this law meets the claimed bound. Subtract the
claimed multiple of s(A) in each column of the game. A response
to every column mixture then gives one distribution for all A.

Contract common winners and delete common outsiders. Both slacks
can only decrease on tracing a mask to this minor. We now have
complementary bases X,Y. Split on every mask of zero slack, using
restriction to the mask and contraction of the mask on its complement.
Both bases fill the mask to rank, so their traces are complementary
bases in each piece. For any other mask the two new ranks sum to
at most the original rank by submodularity. Hence zero slacks stay
zero in every piece. After all these splits take the direct sum M
of the pieces. Require all matches to stay within pieces. Zero-slack
masks are then free. Here and below use slacks before splitting as
upper bounds for the new ones.

If all mass was on zero slacks, finish arbitrarily within pieces.
Otherwise condition the law on positive slack. Write D(i,j) for
conditional separation probability, S ≥ 1 for the conditional mean
of the positive integer slacks. It suffices to pay the claimed
factor times S. Multiplying back by the conditioning probability
proves the original bound.

## Price the unused slots

Let F be the minimum cost of m pairs at distances D within pieces.
The bipartite matching LP gives the dual

    F = m t − Σᵢ uᵢ − Σⱼ vⱼ,
    uᵢ,vⱼ ≥ 0,    t ≤ D(i,j) + uᵢ + vⱼ

for allowed pairs i in X and j in Y. This is the unit-capacity
minimum-cost flow problem with m units. We may take 0 ≤ t ≤ 1.
If t > 1, in each piece the two minimum potentials sum to at least
t−1 by completeness. Reduce them uniformly on each shore by amounts
summing to t−1 without going negative. Lowering t to 1 preserves
feasibility and saves d(t−1) in potentials at cost m(t−1).
Empty pieces can be discarded. At t ≤ 0 the desired bound is immediate.

Use δ(i,j) = min(t,D(i,j)). For the minimum cost W of a perfect
matching in this capped distance we have

    F + (d−m)t ≤ W.                                           (1)

Indeed the dual edge inequalities still hold with δ. Sum them over
any perfect matching. In fact equality holds at the optimal dual price. Extend an optimal
m-matching to a perfect matching inside the balanced pieces, paying
at most t for each extra edge. One can also find a suitable price
without dual variables. Let Fⱼ be the cheapest j-matching cost.
Then Fⱼ is convex in j. Superimpose optimal matchings of sizes j−1
and j+1 and swap their edges along one alternating path with one
extra edge of the larger matching. This gives two j-matchings with
the same combined cost. The capped optimum equals
min over j of Fⱼ+(d−j)t, by extension in one direction and keeping
just the edges cheaper than t in the other. Thus t = Fₘ−Fₘ₋₁ works.
[This checker](../../scripts/check_full_pairs.py) exhausts costs in
{0,1,2} on small balanced pieces.

Within each piece δ is a pseudometric. By
[the Lipschitz assignment argument](../cuts/MASK_TRANSPORT.md#proof)
there is a function h with values in [0,t] such that

    W = Σ_X h − Σ_Y h,    |h(i)−h(j)| ≤ δ(i,j) within each piece.

Apply the argument separately per piece and translate its minimum
to zero. Equivalently take optimal perfect-assignment dual variables
a,b and use h(i) = min over j in the local Y of δ(i,j)−b(j).
The triangle inequality gives the Lipschitz bound, and each matched
edge is tight for the difference. Translations cancel by balance.

## Sample the scales once

Put

    ε = t(d−m+1)/(8d),    L = ceil(log₂(t/ε)),
    H = ceil(64 ln(2d)),  zⱼ = t/2ʲ for 0 ≤ j ≤ L.

At level j sample ceil(4H/zⱼ) masks independently with replacement.
Give each copy a scale σⱼ = √(8/H) zⱼ. Fix a realisation with both
properties below.

* For every within-piece pair of distance δ > ε, at the first
  level with zⱼ ≤ δ at least H copies separate it.
* The sum of scale times slack over all sampled copies is
  O((L+1)√H S).

Indeed the designated count has mean at least 4H, so the probability
of falling below H is at most exp(−H/2) by the binomial lower tail
bound. Union bound over at most 4d² pairs. The expected bill per
level is at most 5√(8H) S since zⱼ ≤ 1. Markov at twice the mean
leaves positive probability of both properties. Designate H
separating copies for each required pair. Use the same samples
throughout the proof.

## Compare all scales to one function

Write f for the maximum basis score in M and a = 1/√(2π).
Give each sampled copy of scale σ initial price 4σ. A label receives
the sum of the prices of the copies containing it. For T steps
perform the following experiment as in [stopped prices](../cuts/STOPPED_PRICES.md).

* Add independent centred Gaussian increments of variance σ²/T to
  live copies. Freeze each price at its first nonpositive value.
  Also add independent centred noise of variance ε²/T per label
  directly to the scores at each step.
* If before any step fewer than H/2 designated copies remain live
  for any required pair, switch permanently to fresh reference
  increments, leaving earlier scores intact. A reference increment
  adds g h(i)/√T to every label i for one common standard normal g.

The conditional variance of every within-piece difference dominates
the reference variance. Small distances use the individual noise.
At a larger distance at least H/2 copies give variance at least

    (H/2) (8/H) zⱼ² / T = 4zⱼ²/T ≥ δ²/T,

since δ ≤ 2zⱼ. This comparison holds also after switching.
By [Gaussian comparison](../cuts/GAUSSIAN_CUT.md#a-comparison-principle-for-matroid-bases)
the expected final f dominates the pure reference process from the
same initial scores. Compare prefixes of the experiment followed
by independent reference suffixes, conditioning on the past and
the common suffix at the differing step. Only within-piece
variances matter because f is the sum of the piece optima.

Subtract the initial sum of price times mask rank in M. On the
reference side play X for positive total Gaussian and Y otherwise.
The resulting expected excess is at least

    a W − 2 Σ_copies σ s(mask).

On the experimental side the expected excess is at most

    2d a ε + a t/4 + o(1) as T → ∞.

Here are the charges. Each copy price has unchanged expectation.
Positive prices contribute at most price times rank. The expected
negative overshoot per copy is bounded by σ times the expected
maximum of T absolute standard normals divided by √T, tending to
zero with the sample list fixed. The individual noise is independent
of the stopping time, determined by copy walks alone, so every
label costs at most aε in expected positive part. A pre-drawn
copy walk freezes with probability at most exp(−8) by the Gaussian
exponential martingale bound. The walks are independent. Thus the
switch probability is at most

    4d² · 2^H · exp(−4H) ≤ 1/(4d).

Conditional on switching, the fresh suffix costs at most adt in
expectation since the score coefficients lie in [0,t] and the
rank is d. This accounts for the last term involving t.

Consequently

    W ≤ O((L+1)√H S) + 2dε + t/4.

Subtract (d−m)t by (1). The remaining additive term is at most
t/2 ≤ S/2, including at m=d. This proves the theorem.

## Paired samples

For two complementary bases draw the perfect matching once and
take one independent fair choice per pair. Every sample has
exactly d labels, and for every fixed A its count has mean |A|/2
even conditional on the matching. Its unconditional variance is
one quarter of the expected split count. In particular every tight
mask is exactly balanced simultaneously, almost surely.

For any fixed strict price order, the expected total distance of
the partners in that order is at most O(log^(3/2)(2d)) times the
sum of slacks over all prefixes. The distribution is the same for
every order. Neither statement ensures independence of the sample
in the matroid or identifies a winning member of a pair. Turning
this preparation into linear comparison progress on general
[flat prefixes](../pivots/FLAT_PREFIX.md) remains open.

[Lean](../../LinearMatroid/FullPairs.lean) checks the clipped triangle
inequality, dual edge and summation rules, geometric scale selection,
variance and cost arithmetic, and absorption of the unused slots.
The [Lipschitz extension](../../LinearMatroid/MaskTransport.lean) and
[stopped-price inequalities](../../LinearMatroid/StoppedPrices.lean)
are separate finite lemmas. The stochastic estimates, LP duality,
minimax and the complete matroid argument are written proofs.
