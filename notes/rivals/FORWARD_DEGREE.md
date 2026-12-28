# What remains after removing verified exchanges

[Pricing certified decisions](../entropy/DECISION_PRICE.md) removes the entropy
deficit assumption entirely on record priors, with exponential
dependence on d. Here the dependence is linear with sharp constant
one. Thanks to [Claude’s audit, §57](https://github.com/matthiasgoergens/linear-matroid/blob/30a83df/FOR_CODEX.md)
for suggesting the sharper constant.

Give a matroid any distribution on strict orders, with minimum
basis G. Let pᵢ = Pr[i ∈ G] and write wᵢ for the surprise in bits
of the realised membership, −log₂ pᵢ on a win, −log₂(1−pᵢ) on a
loss. Set Δ = Σ H₂(pᵢ) − H(G). Take any comparison transcript T,
including the coins. At the true basis draw the undirected graph
joining feasible exchange partners. Erase every edge whose weight
comparison is known from T, including by transitivity. One may
also restrict to an arbitrary set A chosen from T.

**Theorem.** If L is the set of vertices in A of remaining degree
at most d, then

    E Σ_{i∈L} wᵢ ≤ (d+1) [Δ + I(G ; T)].                    (1)

There is no conditioning on the identity of the low-degree labels,
no input size multiplier, and no restriction on original degrees.
In particular many vertices can have all their exchanges already
compared only if the transcript reveals information or the membership
bits already have substantial dependencies. The factor is linear in
d rather than the exponential dependence in the
[short circuit estimate](SHORT_WITNESS.md), which also handles
circuits unrelated to the actual basis.

On a [hard sequence](HARD_SPLITS.md) with Δ = o(n), any O(n)
comparison experiment still leaves almost every uncertain label
with a growing number of **uncompared actual exchange partners**.
Take A = {i : δ ≤ pᵢ ≤ 1−δ} for fixed δ > 0, so each such neighbour
is itself uncertain. Every term counted costs at least −log₂(1−δ).
This is a statement about the graph at G, even if the algorithm
cannot name G. Optimising over all feasible answers to collect a
union of possible exchanges can only increase degrees.

## A reciprocal degree bound after erasing comparisons

Write dᵢ for the degree inside A after erasing known edges. Then

    E Σ_{i∈A} wᵢ / (1+dᵢ) ≤ Δ + I(G ; T).                    (4)

This implies (1) by keeping just the vertices of degree at most d.
For a sharp example, on a single parallel pair with a fair order
and no observations each label has surprise one and degree one.
Both sides of (4) equal one, and (1) is tight for d = 1.

**Why an erased neighbour is unnecessary.** For any alternative
answer H at the same transcript take one order yielding it.
The [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
pairs *every* changed label with another changed label by an
exchange at G whose comparison reverses in that other order.
None of those edges was erased. Thus if H agrees with G on the
exterior and the remaining neighbours of i it must agree at i.
The matching can be different for every alternative.

Read the exterior membership bits first, then A in an independent
uniform permutation. Conditional on T,G, a vertex i is last among
itself and its remaining neighbours with probability 1/(1+dᵢ).
On that event the preceding argument forces its bit. Apply the
forced-bit budget proved below and sum. The permutation orders
**queries about membership**, so it need not respect any comparison.

More generally replace dᵢ by the minimum number of other bits
inside A which, at their realised values together with the exterior
and T, determine bit i on the posterior support. Choose one such
witness per label before drawing the permutation. The same proof
works, with a zero contribution if no such witness exists. These
witnesses can overlap and need not be known to the algorithm.

## Adaptive reveal orders

After seeing T, imagine reading the true membership bits one at
a time for free. Pick each next label as a function of T, past
reads and independent coins. Let Dᵢ count the unerased neighbours
of i read *after* i in this procedure. For every 0 < q ≤ 1,

    E Σᵢ wᵢ q (1−q)^Dᵢ ≤ Δ + I(G ; T),                        (2)

with 0⁰ = 1. In particular

    E Σ_{Dᵢ ≤ d} wᵢ ≤ 4(d+1) [Δ + I(G ; T)].                (3)

The bits are proof data. The comparison algorithm does not get
them. No further weight comparisons are allowed in choosing the
reveal order unless already included in T.

**Forced bits.** Once all unerased neighbours of i have been
read, the inversion matching argument forces its bit. Here use
the graph on the full ground set, or read the exterior first.

**Budget.** For any such adaptive reveal order the expected sum of
the surprises of bits forced at their reveal is at most Δ + I(G ; T).
Indeed the divergence of the conditional answer law given T from
the original product averages to this quantity. Expand it by the
chain rule down the decision tree, conditioning on independent
coins. Each new label still has its original marginal under the
reference product. A forced branch contributes precisely wᵢ and
every other conditional divergence is nonnegative.

**Preliminary exposure.** Read an independent sample of labels
first, including each with probability 1−q. Simulate the original
reveal rule, feeding it the sampled bits only when it asks for
them. At an unsampled label read its bit and continue. The
simulated order is identical for every choice of the sample on
the same original input and rule coins. Conditional on that input
and those coins, i is unsampled with all Dᵢ later neighbours
sampled with probability q(1−q)^Dᵢ. It is then forced. Summing
these charges inside the budget proves (2). At q = 1/(2(d+1))
the conditional chance of missing at least one of at most d
neighbours is at most dq ≤ 1/2 by a union bound. This gives (3).

## Scope

For a uniform half-rank matroid and a uniform random order, the
entropy deficit is only logarithmic, but finding the middle cut
in linear comparisons reveals the full answer. Its information
term is linear. Thus (1) restricts the joint behaviour of hard
priors and experiments and supplies no standalone lower bound
against ordinary selection.

[ResidualWitness.lean](../../LinearMatroid/ResidualWitness.lean) checks
erasure given reversal witnesses and the reciprocal count step.
[ExchangePacking.lean](../../LinearMatroid/ExchangePacking.lean) proves
the rank-based Hall bound used for the matching.
[ShortWitness.lean](../../LinearMatroid/ShortWitness.lean) checks
the forced-bit implication assuming the fundamental exchange
property and the thinning constant. The entropy chain rule,
simulation and random permutation argument are written proofs.
