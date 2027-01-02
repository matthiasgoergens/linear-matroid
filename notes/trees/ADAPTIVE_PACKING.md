# Guessing exchange partners after adaptive comparisons

[Two private lists](../exchanges/PRIVATE_SPECTRAL.md) may see their own entire orders for free if both have to name the same witness.

**Update.** [Extrema packing](../adaptive-tests/EXTREMA_PACKING.md) handles whole
stars of inequalities and bounded rounds of set-minimum tests.

[Exchange packing](../exchanges/EXCHANGE_PACKING.md) hides many disagreements
from every fixed low-entropy graph. It also works after any one
preparation chosen in advance. Here **one coupling resists all
adaptive list algorithms simultaneously**. This gives a sufficient
condition for linear comparisons in terms of predicting partners,
with no requirement to predict which endpoint wins.

## The experiment

Fix a prior on strict orders P of n ≥ 1 labels. Let G(P) be the greedy
minimum basis. Fix a rule J(P,Q) pairing G(P) − G(Q) to G(Q) − G(P)
by inversions. We can require [feasibility at the first basis](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching).
The rule can depend on both orders but must be fixed before constructing
the coupling.

A learner makes comparisons on P and records a transcript T including
its coins. Draw Q independently from the posterior given T. This is a
coupling of two orders with the same marginal. Write J = J(P,Q).
Predicting G(Q) gives expected misses

    E |J| = E ∑ₓ Pr[x wins | T] Pr[x loses | T].

A tester sees only P through its own comparisons, with fresh coins.
It returns a graph D(P) of guessed pairs. Its score is the expected
number of pairs in J it catches. It can know the coupling, the prior
and the matching rule. It never sees T or Q. Graph size and tester
cost are both measured in expectation under the original prior.

**Theorem.** Fix a mean comparison allowance c, a mean graph size
allowance nd with d ≥ 1, and a positive integer t. There is a learner
of expected cost

    t c + O(n log₂(2 + td))

such that every tester within both allowances scores at most

    n [α + d (1−α)^t]                                      (1)

for a chosen 0 ≤ α ≤ 1. In particular we can achieve

    n min(1, (1 + ln(td))/t)

using α = min(1, ln(td)/t). If a tester has cost c' and expected
size nd', multiply (1) by max(1,c'/c,d'/d) for positive c. Simply
run that tester with the reciprocal probability and otherwise return
nothing. By exchangeability we can also protect both sides at once
by including a choice of side in the game, as explained below.

## Proof

First suppose we know a distribution on testers. Draw t independent
testers and run them on the **same** order P. Learn the directions
of the union of their output graphs. This last step is why we can
afford very long lists. A graph with m edges has at most
(1+2m/n)^n acyclic orientations by the [indegree bound](../exchanges/EXCHANGE_PACKING.md#an-exponential-lower-bound-on-partner-lists).
Apply [graph learning](../entropy/STAR_ENTROPY.md) with the uniform menu of
acyclic orientations given that graph. Its pointwise guarantee works
even for graphs selected by inspecting P. Jensen's inequality gives
the claimed cost since E m ≤ tnd.

Now draw Q given the learner's transcript. Every pair in J must have
escaped the entire union because its direction reverses. Fix P and
let p_e be the probability that one fresh tester from the mixture
proposes pair e. The conditional score against a fresh test given P,Q
is ∑_{e∈J} p_e. On every run this is bounded above by

    α n + ∑_{e : p_e > α} p_e 1[e escaped the union].

Crucially J can depend on the sampled graphs through Q. We have
removed J from the second term before taking expectations. Given P,
edge e escapes with probability (1−p_e)^t. Thus the mean score is
at most α n + (1−α)^t E ∑_e p_e, proving (1) for this mixture.

Finite minimax makes the learner work simultaneously. After caching
repeated comparisons there are finitely many deterministic trees
with graph outputs. The allowed tester mixtures form a polytope
cut out by the two mean budgets. Use its vertices as the test actions.
Likewise a learner can record its deterministic tree and reached
leaf. This retains all observed comparisons and determines the
posterior. Randomised learners are mixtures of these actions, with
one mean cost constraint. Payoffs are bilinear because the learner's
tree identity is recorded. The construction above answers every
mixture of allowed tests at the stated common cost.

For two-sided protection allow each tester to choose in advance
whether to see P or Q. Run all sampled testers on P as before.
For the Q-side part of the score exchange the two orders, replacing
J(P,Q) by J(Q,P). Both matchings reverse only unlearned pairs.
Use the unconditional
loads p_e for all testers, bounding each of the two matchings by
α n for light edges. This gives **2α n + nd(1−α)^t** for the combined
game, since each heavy edge contributes at most its total load.
When the rule is symmetric as an undirected pairing the original
bound applies directly.

## A sufficient condition for solving arbitrary matroids

Fix ε = 1/96. Suppose that for every matroid and prior we can choose
a matching rule such that for **every** posterior coupling with
E |J| > εn there is some tester using O(n) expected comparisons and
O(n) expected pairs that catches at least βn partners in expectation.
All constants must be absolute. The tester may be different for
each coupling.

Then take d and c/n large enough for these testers, and t a constant
large enough to make (1) less than βn. The resulting learner must
have E |J| ≤ εn. Its prediction has rank size. To pass from prior
averages to each input, use finite minimax again on loss

    missed winners + (ε/A) × comparisons,

where An bounds learner cost. This gives simultaneous expected misses
at most 2εn and cost at most 2An on each order. Apply
[shared sample repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
with fresh predictions on minors. This would solve the general
problem. We have not constructed such testers in general.

## What would have to remain hidden

On the [hard record priors](../rivals/HARD_SPLITS.md), let R tend to infinity
and let the initial membership variance be at least δn. Set c = Cn
for any fixed C > 0. Choose t = floor(aR) and d = exp(γt).
Choose γ > 0 small compared with δ, then a > 0 sufficiently small
given C, γ and δ. By the [record variance bound](../exchanges/EXCHANGE_PACKING.md#consequence-for-the-main-conjecture)
the learner's cost divided by R is at most δn/2 for large R, so
E |J| ≥ δn/2. But (1) bounds every tester's score by
(γ + o(1)) n. Even lists exponential in R can miss a linear number
of exchanges after arbitrary Cn expected comparisons.

For example let U be the transcript of **any** such tester before
choosing its lists. For every x let Lₓ be its partner in J, or a
special unmatched symbol. List the floor(d) most likely actual
partners given U at each x. Every pair escaping both lists has
conditional probability at most 1/(floor(d)+1) at both ends. For
γ < δ/4 this proves, simultaneously for every such U,

    ∑ₓ H(Lₓ | U) = Ω(nR).

This is a sum of marginal entropies. The coupling and the rule can
be known when designing U. Access to the learner's private transcript
would change the game.

## Formal scope

[Lean](../../LinearMatroid/AdaptivePacking.lean) checks the counting
inequality for a uniform multiset of m testers with threshold h/m.
Each pair contributes on at most (m−hits)^t sample strings even if
the matching is chosen afterwards. The averaging, graph learning,
minimax and matroid implications are written proofs.
