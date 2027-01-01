# A polynomial price for one reliable membership guess

[Scrambling multiple coordinates together](HIDDEN_FIBRES.md) gives a superpolylogarithmic binary lower bound and exponents approaching 1/4 at sufficiently high constant confidence over growing fields.

[Batching reports](FIELD_BATCH.md) improves the individual upper bound to O(√(q log q)) and obtains q² log q reports within the same asymptotic budget.

How much must we spend before a comparison experiment pays for
itself? The [torus](TORUS_REPORTS.md) needs a logarithmic number of
reports to amortise its search. Over growing finite fields even a
**polynomial** number can be necessary. The trick is to scramble
the names of the field elements independently of the linear map.
A transcript involving distinct first coordinates then says nothing
about which linear form supplied them, beyond the absence of collisions.

For q a power of two, n = q³, there is a strictly balanced matroid
represented over the field of q elements, with two public complementary
bases, and a prior on strict orders with the following properties.

* Predicting one membership bit of the player's choice with probability
  at least 90% takes Ω(√q) = Ω(n^(1/6)) expected comparisons.
  O(√q log q) comparisons suffice for any fixed success target below one.
* With at most s distinct membership guesses per run, write R for
  their number, e for errors and c for comparisons. Even allowing
  abstention and unrestricted adaptivity,

      E[R − 8e] ≤ (3s/h) E c,         h = floor(√q/2).            (1)

  Thus for any fixed positive comparison price, s = o(n^(1/6))
  cannot suffice for a profitable [winner report](../prediction/STRICT_GAME.md).
* The exact promised optimum takes Θ(q log q) comparisons, far below
  n. Both the individual lower bound and the exact lower bound are
  in prior expectation. The exact upper bound works on every order
  in the support.

[Scalar blocks](SCALAR_BLOCKS.md) transfer these bounds to a binary matroid with a logarithmic size increase. Below
we also obtain a positive power of n for **any fixed advantage** over
chance, with an exponent depending on the advantage, even under the
[flat game](../prediction/FLAT_GAME.md) promises.

## A lexicographic order of scrambled symbols

Use odd dimension m ≥ 3, n = q^m and D = (m(q−1)−1)/2. The labels
are x in the vector space F_q^m. Give x the column of evaluations of
all monomials with individual exponents below q and total degree at
most D. The number of rows is n/2 by complementing all exponents.

Choose a uniform invertible matrix U and m independent uniform
permutations σᵢ from the field to the digits 0,…,q−1. Sort by the
lexicographic order of the digit vectors

    aᵢ(x) = σᵢ((Ux)ᵢ).

**Greedy takes exactly the labels with Σᵢ aᵢ(x) ≤ D.** For any such
x form the polynomial

    ∏ᵢ ∏_{j < aᵢ(x)} ((Uz)ᵢ − σᵢ⁻¹(j)).

It vanishes on all earlier z and is nonzero at x. Its degree is at
most D. Reducing by zᵢ^q = zᵢ if necessary never raises total degree.
This row combination certifies that x raises rank. There are already
n/2 such labels so nobody else wins. This extends the
[binary affine argument](../prediction/AFFINE_ORDER.md) to arbitrary
orderings of the symbols. Reversing every digit order supplies the
complementary basis, including for a fixed public choice of parameters.

The affine group preserves rank by substitution and reduction in
both directions. By the two bases 2r(S) ≥ |S|. Equality sets are
closed under intersection by submodularity. If a minimal nonempty
one were proper, take a point in it and use affine maps fixing that
point to send a second point outside. Such a second point exists
since there are no loops. Intersection would contradict minimality.
This proves strict balance.

## The first collision

Call an endpoint exposed when it has occurred in a comparison.
Let f be the first row of U. Stop the analysis when two distinct
exposed labels have the same f-value, even if the algorithm does
not compare them to each other. Also stop at h comparisons.

Fix a deterministic tree. At a node of depth j < h reached without
a collision, the conditional law of f is uniform over nonzero forms
injective on the exposed set. Indeed for every such form, the
probability of the fixed comparison path is the same. Its signs
depend only on the relative order of distinct symbols under the
uniform σ₁. Adaptively choosing labels along that path causes no
further constraint. Later permutations have not been used.

A fixed pair collides for a fraction (q^(m−1)−1)/(q^m−1) ≤ 1/q
of all nonzero forms. At most 2j² pairs have been excluded. The
next comparison introduces at most 4j+1 new pairs, so its conditional
collision probability is at most

    (4j+1)/(q−2j²) ≤ 2/h.

Sum over all live nodes, multiplying by reach probability. The chance
of stopping for a collision is at most 2 E c/h. The chance of paying
h comparisons is at most E c/h. Thus the total exceptional mass is
at most 3 E c/h. The argument also holds after averaging private coins.

On a nonexceptional leaf, even given U and σ₁, each named label has
independent uniform digits in the remaining positions. This applies
to labels chosen from the transcript and also to unqueried labels.
We do not require independence **between** reports.

For m = 3 and q = 2k, D = 3k−2. Even if the first digit is zero, the
last two cause a loss with probability k(k+1)/(2q²) ≥ 1/8, by counting
the top triangle. By reversal the probability of winning is also
at least 1/8. Summing expected errors proves (1), since on exceptional
runs at most s units of score are available. For one mandatory guess,
success is at most 7/8 + 3 E c/(8h). This proves the claimed lower
bound including variable running times.

## Finding a collision without seeing any symbols

Here is a near-matching upper bound for m = 3. Fix an allowed failure
probability δ > 0. All constants may depend on δ. Take C√q uniform
independent sample labels, rounding up. With probability as close
to one as desired there is an f-collision, since the f-values are
independent uniform draws and the no-collision probability is at
most exp(−binom(sample size,2)/q). Repeated labels have probability
O(1/q²). Use the following comparison fingerprints to find a pair.

For each of L = ceil(12 ln q) trials draw independent uniform vectors
w,z. For each sampled label x record whether x+w precedes z. Use
the same w,z across the sample. Identical labels can be handled by
returning false. Group the resulting bit strings using free computation.

* Fix one true collision from the sample using only f and the sample.
  Its bits can differ only when f(z) equals their common translated
  value, with probability 1/q per trial.
* For any fixed noncolliding pair, expose the random permutation σ₁
  only on the three field values used in each of its trials. With
  conditional probability 1−O(L/q) the three are distinct and new,
  since each is marginally uniform and the translated pair is distinct.
  When new, the pivot symbol is between the two others with probability
  1/3. Thus the probability of identical strings is at most (3/4)^L
  for large q. Union bound over O(q) pairs. This analysis exposes
  just one pair's history at a time.

Hence except with probability o(1) on samples having a collision we
recover a collided pair. For precision in the next step choose the
first matching pair in a fixed enumeration. With high probability it
is the first true collision, chosen without reference to U's later
rows or any permutation. Analyse that ideal choice and add the
probability of a mismatch, without conditioning on test success.

Let v be the difference of this pair. Independently draw a constant
number of uniform labels and take their minimum x. Its first digit
is below q/8 with arbitrarily high probability, and ties in the first
digit among these constant draws have probability O(1/q). Ignoring
ties, this choice only uses f and σ₁. Conditional on f and v, the
second row of U is nonzero on v except with probability O(1/q), since
it is uniform outside the span of f. On the line x+tv the first
digit is constant. Take the minimum of a sufficiently large constant
number of distinct parameters t. The second digits are a uniform
sample without replacement, so with arbitrarily high probability
the minimum is below q/8 too. These two small digits force a win
whatever the third digit is, for large q. Choosing the constants
and then q sufficiently large gives failure at most δ. The comparison
bill is O(√q log q).

## Exact recovery shares the searches

For any nonzero v let i be the first row with (Uv)ᵢ nonzero.
On the line x+tv the keys are ordered just by

    σᵢ((Ux)ᵢ + t (Uv)ᵢ).

Sort the q parameters first for x = 0, then for each coordinate
vector x. Subtract the first parameter in each new sorted list
from the first parameter in the original list. This reads the
coefficients of the linear form g(x) = (Ux)ᵢ/(Uv)ᵢ. The original
sorted list gives the digit of every g-value. Thus we know this
digit on every label without knowing i. Choose the next nonzero
v in the common kernel of all recovered forms. Its first active
row is fresh. Repeat m times and add the digits. This costs
O(m² q log q) comparisons, deterministic on the promise.

Conversely, even given U and all permutations except σ₁, the optimum
determines σ₁. In each f-fibre the number of winners strictly
decreases with the first digit since every intervening sum of the
other digits is attained. Thus there are q! equiprobable answers
after conditioning. The binary-tree entropy bound gives Ω(q log q).

## Any fixed advantage and the flat game

Condition on the first digit. For odd m the range of possible win
probabilities over that digit is O(1/√m). Indeed write each remaining
uniform digit as an independent low part plus q/2 times a fair bit.
Given the low parts, changing the first digit changes the threshold
on the sum of those bits by less than two. At most two binomial
atoms are crossed, each O(1/√m) by the central binomial estimate.
The unconditional mean is 1/2. Choosing a sufficiently large **fixed**
odd m for the desired advantage ε, nonexceptional success is at most
1/2+ε/2. Thus success 1/2+ε needs Ω_ε(n^(1/(2m))) comparisons.

Each prefix is a union of whole first-digit fibres and at most one
partial fibre. Its surplus 2r(P)−|P| is at most O(n/√m)+n/q by
the same section counts. For any fixed flat game parameter d, take
m sufficiently large that twice this bound plus one is at most n/d
for large q. Mix in probability 1/q uniformly over every order
satisfying the n/d cap. The [support argument](../prediction/FLAT_GAME.md#restoring-the-support-conditions)
gives all the required promises. In (1) one may use penalty 128
instead of 8. The new component adds at most s/q to expected score
for deterministic trees asking a question, absorbed in O(s E c/h).
A deterministic tree asking nothing has nonpositive expected score
by the original fair marginals and small mixture weight. Average
only then over the coins. Thus even on this restricted game there
is a positive exponent depending on d below which a cap on reports
cannot work. The exact line decoder is for the unmixed promise.

## Checks

[Lean](../../LinearMatroid/FieldReports.lean) checks the triangle
inequality for the digit cutoff, the conditional hazard arithmetic,
the charge over a truncated tree and the price calculation. The
field construction, counting, probability laws and algorithms are
written proofs. The [test](../../scripts/check_field_reports.py)
compares direct field elimination, the digit formula and the exact
line decoder over fields of sizes 2,4,8.
