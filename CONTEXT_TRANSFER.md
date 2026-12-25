# Guess outside winners once, then solve in two pieces

Fix a prior on strict orders of a matroid on A ⊔ B, with n labels.
Write Y and Z for the parts of its minimum basis G on A and B.
Write F(X) for the minimum basis on A after contracting X ⊆ B and
deleting B − X, always using the real order on A. Use J for the
reverse operation on B. All entropies here are **in bits**.

Draw R by tossing independent coins on B with probabilities
pᵢ = Pr[i ∈ Z], independently of the real order. Solve

    U = F(R),     V = J(U).

The second minor depends on the first answer. No tests across the
cut are needed for this prediction. Even dependent R is legal as
a contraction set. The union U ∪ V need not be a basis.

## A bound using a hidden certificate

Given Y, a message C describes a set of possible internal orders
on A containing the real one. For the actual exterior Z, **every**
order in that set must give Y in the projected problem. The message
can depend on the input and private randomness. Neither solver
gets it. For example, take the entire order on A, or give just
comparisons certifying the internal exchanges at Y in the true
projection. The encoding must describe the set without using Z.

Put b = |B| and

    d = Σ_{i∈B} H₂(pᵢ) − H(Z | Y),
    l = I(Z ; C | Y).

Then

    E |U △ Y| ≤ √((ln 2)/2 · b · (d + l)),
    E |(U ∪ V) △ G| ≤ 2 E |U △ Y|.                         (1)

Only the first side needs a certificate. The first term d is at
most the [full entropy deficit](WINDOW_SWEEP.md) of G. It can be
much smaller if the dependencies lie inside A. For example, if
Z has high entropy conditional on Y, its fixed cardinality given
Y need cost only logarithmically many bits. The second term charges
only information about Z beyond Y, even for a very long message.

**Proof.** We have F(Z) = Y and J(Y) = Z by optimality with the
outside membership fixed. Adding one contraction to X only removes
winners on A by diminishing returns. The number of winners there
is r(X ∪ A) − r(X), which drops by at most one. Thus for any fixed
order the map F is 1-Lipschitz in Hamming distance, and so is J.
This proves the second inequality.

For the first one, generate the real input and C **first**. Given
their values, couple a fresh Z' of law Z conditional on (Y,C) to
a product R. Use fresh independent uniforms, one per coordinate,
testing each against pᵢ and against the conditional chance of that
bit of Z' given Y,C and the earlier bits of Z'. Thus R really is
independent of the input. Every positive-probability Z' paired
with this Y,C gives Y under the **real** internal order, since
that order belongs to the common set specified by Y,C. Hence

    |F(R) △ Y| ≤ |R △ Z'|.

At each bit the mismatch chance is the absolute difference of the
two probabilities. Its square is at most (ln 2)/2 times their
binary relative entropy in bits by Pinsker. The expected sum of
those divergences is Σ H₂(pᵢ) − H(Z | Y,C) = d + l by the chain
rule. Cauchy–Schwarz gives (1). Coupling directly to the actual Z
could give R information about the order and would be invalid.

The same proof permits approximate messages. If the worst error
over the described orders at the actual Z has expectation a,
add a to the first bound. The resampled triple (Y,C,Z') has the
same distribution as (Y,C,Z), so its worst error has the same
mean. In particular one can omit internal exchange comparisons
incident to a small exceptional set, provided the other required
comparisons are certified. For an exceptional set of size k,
force its membership to agree with Y. All remaining exchanges
at Y are certified, making Y the forced optimum. Each forcing
changes at most two bits of the lifted optimum, by the
[cover argument](IMPROVING_CUTS.md#why-one-covered-label-costs-at-most-one-mistake).
Thus the worst error is at most 2k.

## A direct test without designing a message

For an individual input and tolerance t let s be the probability
over the product coins alone that |F(R) △ Y| ≤ t. Then

    E_R |F(R) △ Y| ≤ t + √(b ln(1/s)/2).                     (2)

Couple the product to itself conditioned on success using the same
bit argument. The relative entropy in nats is exactly ln(1/s).
Equivalently this is bounded differences for distance from success.
Take b positive, the empty exterior being trivial. Thus even an
exponentially small chance with exponent o(n) of making o(n)
mistakes suffices. There is **no repetition** in the algorithm.
For an exact certificate the conditional distribution of Z given
Y,C is supported on success for the real order. Its divergence
from the product therefore dominates log₂(1/s) at t = 0.

For instance take a uniform matroid of rank n/2, n divisible by
four, and a uniform basis with n/4 labels on each side. Place all
winners first. Permute the winners on A to encode Z injectively
(for sufficiently large n). The full internal order discloses
Θ(n) bits about Z given Y. Yet the single rule 'all Y before the
rest of A' is a constant message given Y. Here d = O(log n) and
the exact success probability is Θ(1/√n), the central binomial
mass on B. In fact the first error is precisely ||R| − n/4|.

## Consequences for the comparison problem

* When both projected solves cost O(n) expected comparisons in
  total, [repair](REPAIR_FRONTIER.md) with [FLOOD](FLOOD.md)
  gives exact expected cost O(n + √(b(d+l)) H log₂³(2H)),
  H = 1 + log* n. This is an average over the given prior. For
  a worst-input conclusion by minimax one needs a uniform cost
  guarantee for every prior, allowing different cuts and solvers.
* On the [hard sequence](HARD_SPLITS.md), whenever d+l = o(n),
  the two sides must have the same limiting marginal histogram,
  up to o(n) in the unnormalised test sums, even if neither
  projected solve is cheap. To see this, run the record argument
  in the order A then B. At the second step the matroid is known
  given R,U. All conditional cost bounds apply at that history.
  The entropy term uses H(U | R) + H(V | R,U) as before. Rank
  density in the second block is its conditional answer size
  divided by b. All other statistics are computed just before
  the corresponding solve. Thus the dispersion proof applies
  unchanged. Replacing predicted bits by real ones costs o(n)
  by (1). For either macroscopic side the conditional cost must
  also approach the record per unit potential in probability.
* In particular, on a hard subsequence with full entropy deficit
  o(n), any fixed cut separating two different marginal populations
  by a linear test discrepancy must leak Ω(n) bits **in each
  direction**, for every such certificate with a = o(n). Apply
  the one-way result twice, reversing the cut. More directly,
  for small enough fixed ε > 0 a positive fraction of inputs
  must have s ≤ exp(−ε² n) at t = εn in each direction separately.
  Otherwise (2) along a diagonal subsequence gives o(n) mean error.
  The two bad events need not coincide.

This leaves open homogeneous marginals and the possibility that
internal comparisons encode substantial information about outside
winners in both directions. The argument does not establish a
universal linear comparison bound.

[ContextTransfer.lean](LinearMatroid/ContextTransfer.lean) proves
the fixed-order Hamming inequality from rank axioms. The exact
projection identity uses [LocalOrder.residual](LinearMatroid/LocalOrder.lean).
The probabilistic and record arguments above are written proofs.
