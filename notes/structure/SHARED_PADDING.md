# Almost every half is a basis, yet prediction is as hard as in general

[Nested certificates](../sampling/POOL_FEEDBACK.md) use the same padding to obtain pools in both orientations and charge their ranks jointly.

[Posterior peeling](../prediction/POSTERIOR_PEEL.md) allows a common deletion of
unlikely winners before counting hidden exceptions. Two supplied
bases suffice even when the prediction can choose either polarity.

Here is a way to transfer **any** linear-comparison membership prediction
rate on two bases to arbitrary matroids, with arbitrarily small additive
loss. The [earlier transfer](../sampling/TILT_PAIR.md#1-a-balanced-predictor-loses-at-most-half-its-advantage)
lost half the advantage over guessing. The trick is to amortise the
same dummy labels over many copies, alternating the problem and its
reversed dual. Only weight comparisons are charged.

## A restricted test family

Fix an integer t ≥ 1. For any n-label matroid M, n > 0, build an
instance of size N = 2(t+4)n with these simultaneous properties.

* Two explicit disjoint bases partition the labels. The matroid is
  isomorphic to its dual.
* Every prefix P in the **actual** price order satisfies
  0 ≤ 2r(P) − |P| ≤ 5n. This includes prefixes cutting a copy in two.
* Every cut X has connectivity at least min(4n, |X|, N−|X|).
  In particular every set of at most 4n labels is independent and
  coindependent.
* A uniformly random set of exactly N/2 labels fails to be a basis
  with probability at most t exp(−2n²/N). Thus with exponentially
  high probability for fixed t, **all** prefix ranks on a uniformly
  random permutation agree with the uniform matroid. The hidden
  order need not be random.

The greedy answer contains 2t copies of the original answer, half
complemented. An expected δN wrong bits on this instance yields at
most δ(1+4/t)n expected wrong bits on M. No independence or feasibility
of the predictions is needed.

In particular, for any fixed δ < 5/32 and ε > 0, choose t so that
δ(1+4/t) < 5/32 and 5/(2(t+4)) ≤ ε. It suffices to predict at
rate δ **only on this family** to solve arbitrary matroids exactly
in expected linear comparisons by [thinned repair](../repair/THINNED_SQUARE.md).
Here t is fixed before requiring the guarantee. An unspecified improvement
depending on t might be swallowed by the padding.

## The construction

Use the [free product](../heaps/SELECTIVE_MELD.md#prefix-calculation) in this
order, with k = 4n.

1. A free matroid C on k cheap labels.
2. A chain of t packets, each the direct sum M ⊕ M* of rank n on 2n
   labels. Put M first in its true order, then M* in reversed order.
3. A rank-zero factor D on k expensive labels.

For clarity, appending a factor of rank function s to a product of
total rank b updates the rank a of an earlier subset by

    a' = min(a + |Y|, b + s(Y))

on adjoining the new subset Y. This is a matroid rank. For a left
label the marginal is one exactly when its old marginal is one and
the first term is strictly smaller. For a right label the marginal
is one when its own marginal is one or the first term is strictly
smaller. The strict inequality is b−a > |Y|−s(Y), decreasing under
inclusion. This proves diminishing returns, with zero initial rank
and unit-bounded increments. Expanding the minima shows associativity.
The dual rank formula reverses the factors and dualises each. Swapping
the summands of each packet and reversing the packets therefore gives
self-duality. The [padding connectivity lemma](../lower-bounds/SHUFFLE_BARRIER.md#hiding-the-direct-sum-in-a-highly-connected-matroid)
applies to the entire middle product.

On a prefix, all earlier factors are full and later ones empty, so
the rank simply adds. During a packet the excess is k + 2s(Y) − |Y|,
between k−n and k+n by its rank and nullity bounds. The end factors
ramp from zero to k and back to zero. Every greedy decision is the
decision within its factor. The reversed dual gives exactly the
complement by basis duality. Inter-factor comparisons, including
between the two summands, are free. Other comparisons require at
most one original comparison.

## Counting bases

For a half-set H let u_j count its labels in C and the first j
whole packets. A sufficient condition for independence is

    u_j + n ≤ k + jn       for 0 ≤ j < t.

Indeed the selected labels in C are independent. Before each new
packet the unused rank of the preceding factors is at least n,
enough for the entire nullity of its selected subset. Hence the rank
update takes the first term. The last factor fits because the total
size equals the total rank. Splitting each packet and each end factor
evenly between two colours therefore gives two bases.

For a random half, u_j has the law of the sum of k+2jn draws without
replacement from N bits with half ones. Failure at j requires a
deviation above its mean by more than n. For a short proof, the
probability any specified l draws are all one is at most 2⁻ˡ.
Expanding the product of the factors 1 + (exp(s)−1)Xᵢ for the drawn
bits Xᵢ bounds the centred moment generating
function by cosh(s/2)^(k+2jn) ≤ exp(Ns²/8) for s ≥ 0. Apply Markov
with s = 4n/N and sum over j. The complementary half has the same
bound. A basis at the midpoint makes every earlier prefix independent
and every later prefix spanning.

## Projecting predictions

Choose a uniform one of the 2t middle copies **after** prediction,
complementing the predictions on a dual copy. The expected error
is the expected number of middle errors divided by 2t. This proves
the rate claim, at cost O_t(n). In [the two sampling policies](../sampling/TILT_PAIR.md)
one can consequently take any b < β instead of b < β/2 by choosing
t first and allowing slack for replay. The score improvement becomes
β²/4 − η for arbitrary fixed η > 0. The critical density upper bound
improves to 1 − 1/(4a) − β²/(8a) by letting η tend to zero.

There is also a partial version. Guess any subset of bits, allowing
both signs and abstentions. Score one per guess minus **64/5 per
mistake**. Suppose the expected score is at least cN on the above
family with c > 0 and t large enough that c(t+4) > 4. Guessing only
winners is allowed. The dummy score is at most 8n, so projection
gives expected score at least γn on arbitrary inputs, with
γ = (c(t+4)−4)/t > 0.

To turn this into a full prediction, contract guessed winners, delete
guessed losers and repeat on the remaining minor. Each wrong guess
can change at most one other bit. Indeed deleting one winner preserves
all other winners and rank cannot increase, so at most one new winner
appears. Deleting a loser changes nothing, and contraction is dual.
For a batch, first impose all correct guesses, then the mistaken ones,
bounding the change on untouched labels by the triangle inequality.
Thus each batch contributes at most twice its original mistakes to
the final Hamming error. This does not require independence of the
guessed winners or truncation.

The expected remaining size shrinks by a factor at most 1−γ per step.
Total guesses equal n almost surely. Summing conditional scores, even
the first step gives γn expected surplus and later steps are nonnegative
in expectation. Hence the final expected Hamming error is at most
(5/32)(1−γ)n. Apply thinned repair. In particular this replaces the
penalty 96 in [the two-base partial criterion](../certificates/NOISY.md) by 64/5
when the predictor works on all two-base inputs.

[SharedPadding.lean](../../LinearMatroid/SharedPadding.lean) checks the marginal
inequality for the rank minimum, rank scan, sufficient independence
test, balanced split, prefix and deviation arithmetic, score subtraction
and Hamming error bounds for forcing guesses. For a mixed batch apply
contractBits before deleteBits. Contracting winners can only decrease
the number of errors among disjoint loser guesses. [ShuffleBarrier.lean](../../LinearMatroid/ShuffleBarrier.lean)
checks the padding connectivity inequality. The probabilistic transfer,
matroid construction and recovery arguments are written proofs.
