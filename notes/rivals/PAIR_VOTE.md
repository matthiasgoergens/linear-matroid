# What does the better of two buy?

[Multiscale matching](FULL_PAIRS.md) pairs the two shores completely
with O(log^(3/2)(2d)) expected splits per unit of slack on any matroid.

[Recycling pair losers](HOLD_BIN.md) always produces a basis in at
most r comparisons. A connected example slips below half overlap.
Small circuits reveal useful groups even through a global quota.

Use a strict cheap-first order and n = 2r > 0 labels of rank r.
Let G be the optimal basis. [Half sampling](../../THEORY.md#verification-and-sampling)
gives at most 2r survivors **in expectation** once the sample is
solved and filtered. It need not give exactly 2r or a partition into
two bases. Those are separate conditions.

Independent identically distributed continuous priorities followed
by greedy are equivalent to shuffling and running greedy. The resulting
basis can have unequal marginals, even on two supplied bases. If the
aim is exactly half marginals, flip a fair coin between the two
supplied bases, or use [calibrated priorities](CALIBRATED.md).
Neither needs any real weight comparisons.

## An exact formula before enforcing independence

Make a uniform perfect matching and take the cheaper label of each
pair. Call the resulting prediction S. For the prefix Pᵢ of length i
write Dᵢ = 2 rank(Pᵢ) − i. Then

    E |S ∩ G| = r/2 + Σ_{i=1}^{n−1} Dᵢ / (2(n−1)).

Indeed label i gets in with probability (n−i)/(n−1), and exactly
rank(Pᵢ) winners belong to each prefix. Summing prefix ranks counts
each winner at position i exactly n−i times. Equivalently give
winners sign +1, losers −1. Each unordered pair contributes the
earlier sign minus the later sign when matched. Summed over all
pairs this is twice the sum of proper prefix balances.

On two supplied bases, Dᵢ ≥ 0, since one of their restrictions to
Pᵢ has at least i/2 independent labels. The peak case is uniform
selection with all winners first. There the expectation is
r/2 + r²/(2(2r−1)), about 3r/4. On consecutive parallel pairs
with one required from each, Dᵢ alternates one and zero. The gain
is only r/(2(2r−1)), tending to a quarter of **one label**.
More generally a fixed positive fractional advantage here is
equivalent to max Dᵢ = Ω(n), since successive balances differ by
one and begin and end at zero. Compare [flat prefixes](../pivots/FLAT_PREFIX.md).

If we run greedy on S, its accepted size is rank(S), at least r/2
on two supplied bases. At most r−rank(S) true hits are lost.
A second pass on the rest always completes a basis.

## Greedy completion can slip below half

Take binary columns in order of increasing genuine weight, written
as three-bit integers,

    1, 2, 4, 1, 3, 6.

The first and last triples are bases. The first wins. Over all 720
shuffles the inclusion counts in greedy are

    288, 348, 432, 288, 372, 432.

The expected overlap is 1068/720 = 89/60 < 3/2. The 13 bases have
inclusion counts 5,6,8,5,7,8. Sampling uniformly among bases
therefore gives 19/13, different again and still below half.

Now use t disjoint copies consecutive in weight order. Shuffle,
pair, process all pair winners in pair order by greedy and then
all pair losers in pair order. For a fixed copy, the chance of
any internal match is at most 15/(6t−1). Otherwise permuting its
six labels in the shuffle leaves all comparison outcomes unchanged
at their positions since every opponent is entirely before or
after that copy. Hence the induced processing order is uniform.
Greedy in a direct sum works separately on each copy. Expected
overlap per copy is therefore at most

    89/60 + (3 − 89/60) · 15/(6t−1) < 3/2   for t ≥ 228.

The argument also works with independent random order in each band.
This is a counterexample to these completion rules. Additional
matroid-aware comparisons can solve the gadgets immediately.

Even for arbitrary postprocessing of the comparison answers there
is a limitation on the consecutive parallel pairs. Flip the private
orientations independently. In a uniform grouping into sets of
size k dividing n, full internal sorting reveals a given bit only
when its partner joins it, with probability (k−1)/(n−1). All other
observations are independent of that bit. Thus the expected overlap
of any output basis is at most r/2 + r(k−1)/(2(n−1)) under this
prior, so also on some fixed order. With fresh uniform regrouping
of all labels T times replace the probability by at most T(k−1)/(n−1).
Pairing by the matroid solves this example in one round.

## Convert any weak vote into a genuine basis

Here is an alternative to accepting feasible pair winners in order.
Use signs +1 for in, −1 for out. Let s be any predicted sign vector,
g the signs of G. Write K for the convex hull of the sign vectors
of bases. For a chosen rational scale a ≥ 0 project a s in Euclidean
distance onto K, obtaining v. Draw a basis with mean signs v.
This uses only free computation. Enumerate simplices of affinely
independent basis vectors, project onto their affine spans and keep
the nearest feasible projection. A minimal convex representation
of the minimiser is affinely independent with positive coefficients,
so its affine projection is among these candidates. All arithmetic
is rational.

For every actual g the conditional expectation of the output dot
product with g is

    v·g ≥ a s·g − a²n/4.

Indeed the directional derivative towards g gives
(a s − v)·(g − v) ≤ 0, and a s·v − ‖v‖² ≤ a²n/4 by completing
the square. This works for any known family of feasible answers.

In particular if E[s·g] ≥ βn for known β > 0, take a = 2β.
The output has expected dot product at least β²n. Two basis sign
vectors have dot product four times their overlap minus n. Thus
an expected pair-vote gain Δ over r/2 yields a genuine expected
basis gain at least 4Δ²/n using a known lower bound Δ. No two-base
assumption is needed for this transfer.

## A self-tuning variation

Instead of the matching, pick a uniform proper prefix length i
and find that prefix by linear selection. Predict exactly the prefix.
Now s·g = 2Dᵢ is **known** by a rank check. Negate s if necessary
and use a = 4|Dᵢ|/n. The basis gain is at least Dᵢ²/n, hence at least

    Σ Dᵢ² / (n(n−1))

on average. This needs no advance estimate and even handles negative
balances. The mean square dominates the squared mean in the matching
bound. It still gives little on flat prefixes. For a direct sum one
can apply the rule within each balanced summand, paying linear total
comparisons. On the private pairs this recovers the exact optimum
by taking the obvious pair minima directly.

[Lean](../../LinearMatroid/PairVote.lean) verifies the signed double count,
the projection arithmetic and the six-column enumeration in the
kernel. The probability, geometry and asymptotic arguments are written.
