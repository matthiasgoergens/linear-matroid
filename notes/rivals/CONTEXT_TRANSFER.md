# Guess outside winners once, then solve in two pieces

[Correlated guesses](PROJECTION_CHANNEL.md) extend the bound to
random groups of exterior winners and give the sequential record
argument explicitly, including what is learned in just one direction.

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
[cover argument](../exchanges/IMPROVING_CUTS.md#why-one-covered-label-costs-at-most-one-mistake).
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
  total, [repair](../repair/REPAIR_FRONTIER.md) with [FLOOD](../general/FLOOD.md)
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

[ContextTransfer.lean](../../LinearMatroid/ContextTransfer.lean) proves
the fixed-order Hamming inequality from rank axioms. The exact
projection identity uses [LocalOrder.residual](../../LinearMatroid/LocalOrder.lean).
The probabilistic and record arguments above are written proofs.

## A structural test at a single local answer

For each possible Y, range over all Z for which Y ∪ Z is a basis.
Form the bipartite graph on Y and A − Y with an edge ij when
Y − i + j is a basis after the projection by Z. These are exactly
the internal fundamental exchanges of Y ∪ Z. Record the graph,
without the other data about Z. The orders putting i before j
on every edge certify Y. Consequently l can always be bounded by
the conditional entropy of this graph given Y.

There is a useful further saving. Measure the distance of two
graphs by the minimum number of vertices covering their symmetric
difference. This is a metric by taking unions of covers. For each
Y choose a library of K(Y) graphs covering its possible graphs
within distance k. The library can be computed from the unweighted
matroid. It need never be searched at run time.

**Claim.** With h₂ the binary entropy function and 0 ≤ k ≤ |A|/2,
for nonempty A the same predictor satisfies

    E |U △ Y| ≤ 2k + √((ln 2)/2 · b ·
        (d + E log₂ K(Y) + |A| h₂(k/|A|))).                (3)

Give a centre index and the identities of a cover of size ≤ k.
The described orders respect the centre's edges off the cover.
The real order does so, and all described orders respect the true
edges off that same cover. Apply the approximate certificate bound.
The number of possible covers is at most 2^(|A| h₂(k/|A|)),
by counting small sets under independent coins of bias k/|A|.
The cover identities matter. The centre alone could prescribe a
comparison contradicted by the real order.

For example, partition B into g classes and suppose permutations
inside each class preserve the projection onto A, even if they
change dependencies internal to B. At k = 0 the number of graphs
is at most the product of the class sizes plus one per class,
that is, ∏ⱼ (1+|Bⱼ|). Its logarithm is at most g log₂(1+b/g)
for g positive. This is o(n) whenever g = o(n). The cut can have
linear connectivity, as witnessed by a balanced cut of a uniform
matroid at half rank. More generally (3) allows exponentially
many different neighbourhoods on a few exceptional vertices.

In particular consider a hard cut with linear marginal discrepancy
and d = o(n). There must be constants c,δ > 0 such that with
probability at least δ over Y there are **at least 2^(cn) graphs
for that same Y, pairwise differing on a matching of size ≥ cn**.
Indeed the first error is Ω(n), else the sequential split applies
on a subsequence. Take k a sufficiently small constant fraction
of n in (3), using that |A| is linear. Choose the centres by a
maximal packing at distance greater than k. The logarithm of this
packing could exceed n, so cap the message cost as follows.
On Y with packing size above 2^(cn), send a special symbol and
give no constraints. This costs at most |A| additional errors
times the probability of that event in the approximate certificate
argument, and at most one extra bit for the symbol. Taking c small
enough forces that probability to be bounded below. The matching
description follows from bipartite matching duality, reducing c
if necessary. Under full sublinear deficit the same holds on the
other side. This is a necessary condition, not a hardness proof.

### Stronger packing with actual orders

In fact the witnesses can be taken from the prior's support, with
a direction attached to **every ordered pair**. For a positive
fraction of Y there are exponentially many realisations (πᵢ,Zᵢ)
of the local order and exterior at that Y such that

    F_{πᵢ}(Zᵢ) = Y,     |F_{πᵢ}(Zⱼ) △ Y| ≥ c n    for all i ≠ j.

Here the consistency of each row across all wrong columns is
important. Merely having many distinct graphs gives no such result.

**Proof.** By (2) there are fixed α,β,γ > 0 such that on a set
D of prior mass at least γ the product probability of error below
αn is at most exp(−βn). For the true conditional exterior law
μ_y and product law ν, the mean log likelihood ratio
ln(μ_Y(Z)/ν(Z)) is (ln 2)d = o(n). Its negative part has mean
at most 1, since the mean reciprocal likelihood ratio is at most
1. Discard samples with log ratio above βn/2, losing o(1) mass.
Call the remaining part of D good.

For a positive fraction of y the conditional good mass is at least
γ/4. Fix such a y. Draw independent good realisations conditional
on y. Their exterior law is pointwise at most (4/γ) exp(βn/2)
times ν. Given any one row, an independent column therefore has
probability at most (4/γ) exp(−βn/2) of error below αn. Union
bound over all off-diagonal entries of a square with
⌊exp(βn/5)⌋ rows. For large n a successful array exists.

For i ≠ j, the edges of graph j reversed by πᵢ must contain a
matching of size at least αn/2 by the cover argument. All those
edges are absent in graph i. Thus this also proves the preceding
undirected packing requirement with directional differences.

**The entire array can share any cheap transcript.** Fix any
experiment T with O(n) expected comparisons, including its coins.
In the last proof replace conditioning on Y by conditioning on
(Y,T). The new mean log likelihood ratio is

    (ln 2) (d + I(Z ; T | Y)) ≤ (ln 2) (d + I(G ; T)) = o(n)

by the hard sequence property. Keep the **same product ν** and
the same event D. All constants in the array argument survive,
and now a positive fraction of (Y,T) admit the array. In
particular πᵢ cannot reverse any edge of graph j whose endpoints
were compared, even transitively, since row j respects that edge.

One can even take a growing number of equal-size order intervals
on A and force all the reversed matchings to lie **within**
intervals. Reveal the ordered partition by repeated median selection.
For each fixed interval count this is linear, hence the information
is sublinear. Choose the count tending to infinity sufficiently
slowly by diagonalisation, keeping the information sublinear.
Every row shares the partition, so no edge across intervals can
reverse. This argument offers no prescribed growth rate and does
not let the experiment see Y in advance.

[Tight interval endpoints](TIGHT_QUOTA.md) give a projection bound under near independence for several layouts and a counterexample with certain labels.
