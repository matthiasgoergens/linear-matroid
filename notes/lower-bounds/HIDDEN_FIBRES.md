# A superpolylogarithmic price for the first guess on binary matroids

[Restriction of scalars](SCALAR_BLOCKS.md) now gives polynomial binary startup bounds, including the growing-field exponents below up to a logarithmic size factor.

For every fixed advantage δ in (0,1/2), there are binary matroids
on n labels and known priors on strict orders where naming **one
label of your choice** and predicting its minimum-basis bit with
probability at least 1/2 + δ takes

    2^Ωδ(√log₂ n) expected comparisons.

The same holds under the [flat game](../prediction/FLAT_GAME.md)
promises for any fixed slack parameter, allowing the exponent constant
to depend on it. This strengthens the [binary logarithmic example](TORUS_REPORTS.md).
Over growing fields we get Ω(n^(1/4−ε)) for any fixed ε > 0 at
sufficiently high **constant** confidence depending on ε.

The trick is to scramble entire cosets together. No formula for the
optimum in this scrambled order is needed. Put one coset first, then
last. The two rank increments bound its number of winners wherever
it lands. In the binary example the two bounds are nearly equal and
both close to half the coset.

This separates starting a batch from paying for it. On the basic
prior a single search within a polylogarithmic factor of the lower
bound already unlocks a linear number of guesses, all simultaneously
right with high probability. This leaves general linearity open.

## The matroid and the order

Use the [evaluation matroid](FIELD_REPORTS.md#a-lexicographic-order-of-scrambled-symbols)
on all n = q^m points of F_q^m for q a power of two and m odd.
Its rows evaluate the monomials with individual exponents below q
and total degree at most D = (m(q−1)−1)/2. The rank is n/2.
The affine group acts by matroid automorphisms. There are two
public complementary bases, and 2r(S) > |S| for every nonempty
proper set S. For completeness, in lexicographic order the points
with digit sum at most D form a basis by triangular interpolation
(products of univariate factors vanishing on preceding digits).
Reversing each digit gives the complement. Thus 2r(S) ≥ |S|, and
minimal nonempty equality sets are disjoint by submodularity.
Double transitivity rules out proper ones since there are no loops.

Fix k < m. Choose a uniform codimension-k linear subspace K and
order its Q = q^k cosets by a uniform permutation. Each has P = n/Q
labels. Use public representatives and public binary coordinates on
K once K is specified. Inside every coset use the **same** order of
the offsets, lexicographic after XOR with a uniform secret string Z
of log₂ P bits. Choose Z independently. Addition of any member of K
preserves the cosets and permutes the possible shifts transitively.

For any coset F the rank r(F) is the count B of strings of m−k
base-q digits with sum at most D. Indeed change coordinates to a
coordinate flat, restrict the monomials, and use independence of
reduced polynomials as functions. The rank increment when F comes
last is P−B. To see this, put F last in a coordinate lexicographic
scan. Its first k digits are maximal, so complementing the remaining
digits gives exactly the complementary count. Consequently for
**every** preceding union of cosets the increment lies in [P−B,B]
by diminishing returns.

Conditional on K and the coset permutation, translating by K makes
each label equally likely to win within its coset. Thus **either**
prediction at any specified label has error probability at least

    ρ = (P−B)/P.

## No information about the shift before a collision

Stop the analysis at the first pair of distinct labels touched by
comparisons in the same coset, or after h = floor(√Q/2) comparisons.
Until then even cross-comparisons between previously touched labels
depend only on the coset order. Conditional on a live path, K is
uniform among subspaces separating all touched labels. Each such K
gives the same path probability since the coset names are scrambled.

A specified pair collides with probability (P−1)/(n−1) ≤ 1/Q
by symmetry on nonzero differences. After j < h comparisons at
most 2j² old pairs have been excluded, and the next comparison
introduces at most 4j+1 new pairs. The conditional collision hazard
is at most (4j+1)/(Q−2j²) ≤ 2/h. Summing over reached nodes and
charging the horizon separately gives exceptional probability at
most 3 E c/h for c comparisons. This works with variable stopping
times and private coins, as in [the collision proof](FIELD_REPORTS.md#the-first-collision).

On every ordinary leaf Z is still uniform even given K and the
coset order. This includes predictions at untouched labels. With
R ≤ s guesses and e mistakes, allowing abstention, we have

    E[R − e/ρ] ≤ (3s/h) E c.                                  (1)

In particular one mandatory guess with error at most ρ−γ for
constant γ > 0 costs Ω(√Q). At any fixed positive comparison price
a profitable batch for this penalty needs cap Ω(√Q).

## Binary parameters

Set q = 2 and m−k = 2u, with k odd. The gap 2B−P counts k central
layers of the binary cube. Each has size at most C = binom(2u,u)
and C/P ≤ 1/√(u+1). The latter follows by induction from
(u+1) C_next = (4u+2) C. Thus

    1−2ρ ≤ k/√(u+1).

For any fixed integer L ≥ 2 choose k the largest odd integer at
most √u/L for u large. Then k = Θ_L(√log₂ n), and ρ ≥ (1−1/L)/2.
Take 1/L < δ. Equation (1) gives the claimed bound. In particular
the penalty 128 in the winner game is more than enough.

For a prefix consisting of whole cosets the surplus 2r(S)−|S| is
at most n/L by summing the increment bounds. A partial coset adds
at most P. For slack parameter d take L ≥ 4d and Q sufficiently
large. To give every order of surplus at most n/d positive mass,
mix in weight 1/Q uniformly on those orders. The [support argument](../prediction/FLAT_GAME.md#restoring-the-support-conditions)
applies since the original surplus plus one is within the cap.
The one-guess success probability changes by at most 1/Q. For (1)
with penalty 128 a deterministic tree asking a question pays at
least one comparison, absorbing the added s/Q into O(s E c/h).
A tree making no comparisons has nonpositive score by the original
marginals. Average over coins last.

## Growing fields

Take m = 2k+1 for any fixed k ≥ 1. The complementary count P−B
is the number of strings of k+1 digits summing to at most q/2−1,
by digit reversal. Stars and bars gives

    ρ = binom(q/2+k,k+1)/q^(k+1) ≥ 1/(2^(k+1) (k+1)!).

At error at most half this last constant the exponent is
k/(4k+2), tending to 1/4. For example k = 2 gives Ω(n^(1/5))
at 99% success. The confidence qualification matters. This does
not replace the [90% result](FIELD_REPORTS.md) at its original
confidence, or match the [general upper bound](../general/FIRST_BATCH.md).

## Why learning the grouping suffices

Here is an upper bound for both parameter families on the basic
prior. Write b = log₂ P. In O((b+1)√Q log₂ Q) comparisons we
recover K and Z with probability 1−o(1).

Take 8(b+1) independent batches of ceil(3√Q) uniform labels with
replacement. In each batch the probability of a repeated coset is
at least 1−exp(−binom(ceil(3√Q),2)/Q). Take the first colliding
pair per successful batch by public indices, allowing identical
labels. With high probability at least 2b batches succeed. Given K
and all sampled coset identities, their differences are independent
uniform members of K since the offsets are independent. They span
K over the binary field except with probability at most 2^b 2^(−2b)
by union over nonzero linear functionals.

We can detect those pairs without observing coset identities. Use
the [translated comparison fingerprints](FIELD_REPORTS.md#finding-a-collision-without-seeing-any-symbols)
with T = ceil(20 ln Q) independent trials. In each trial choose
uniform independent w,z and compare every sampled x+w to z, using
false on equality. Use the same w,z across all samples. Each of
the designated pairs has matching bits except with probability
at most T/Q. For a fixed pair in different cosets, expose only
the three coset priorities used in each trial. Conditional on
earlier exposures all three are distinct and new with probability
1−O(T/Q), by uniform marginal translations and an independent
pivot. When new the pivot separates the other two with probability
1/3. The chance of matching throughout is at most (3/4)^T for
large Q. Union bound over O((b+1)Q) within-batch pairs and the
designated collisions, using b = O((log Q)^2). Therefore the first
fingerprint matches reproduce the ideal choices with high probability.
On failure to obtain the right dimension use an arbitrary fallback.

Given K compare zero against each binary coordinate vector inside
the zero coset (choose zero as representative). These b signs reveal
Z. For every coset solve its internal greedy problem twice, once
first and once after contracting all others. Report the last-scan
winners and the first-scan losers. These disjoint sets are correct
by monotonicity, giving 2ρn simultaneous answers without any more
comparisons. Sorting one representative per coset would recover the
entire order for an extra O(Q log Q) comparisons on the same event.
These are high-probability claims under the prior, with no certificate
that the grouping was identified correctly.

## Formal scope

[Lean](../../LinearMatroid/HiddenFibres.lean) checks the central
coefficient estimate given its recurrence, the rank sandwich
arithmetic, scaling, the pair probability bound and the batch
inequality using the [adaptive tree charge](../../LinearMatroid/FieldReports.lean).
The matroid construction, symmetry, distribution and upper algorithm
are written proofs.

[Small binary check](../../scripts/check_hidden_fibres.py) compares
the two sets of certificates to greedy and verifies the per-coset
symmetry over all shifts for each tested permutation. It covers
680 orders in dimensions 3, 5, 7 and 9.
