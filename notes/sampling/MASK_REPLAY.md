# Moving comparisons before a random restriction

[Two sampling policies](TILT_PAIR.md) convert any fixed prediction
advantage on two-base matroids into a quadratic improvement in
certified progress. Repeated replay preserves bit decisions.

The dependence gap in [paid density](../prediction/PAID_DENSITY.md) can be closed.
**At the sampling endpoint there is a fixed sequence of matroids
partitionable into two bases with priors on which every linear-cost
experiment leaves almost all winner probabilities close to 1/2.**
The experiment can be tailored to the particular matroid and prior.
This does not show that a hypothetical hard sequence reaches the
endpoint.

The main result is a general transfer principle. Run a learner on
several independent training restrictions of the *same hidden order*.
Then give it a fresh restriction with no further comparisons. Its
mean squared prediction error can be almost as good as if it had
chosen its comparisons with the fresh restriction in hand.

## The experiment

Fix a matroid on n ≥ 1 labels and an arbitrary prior on strict orders π.
Let S be an independent product mask, with potentially unequal inclusion
probabilities. Write F(π,S) for the indicator vector on all n labels
of the greedy basis of the restriction to S. For any information T
define its risk on S by

    R(S,T) = E Σᵢ Var(Fᵢ(π,S) | S,T).

This is the least expected sum of squared prediction errors. Structural
work including posterior computation is free.

**Theorem.** Let an experiment see S and then compare arbitrary labels,
including labels outside S, with expected cost C and transcript T.
For 0 < ε ≤ 1 choose an integer k satisfying

    k ε² / 8 ≥ 4 ln(k+1),       8/(k+1)² ≤ ε.

One can take k = O(ε⁻² log(2/ε)). An experiment of expected cost kC
run before seeing S gives information H such that

    R(S,H) ≤ R(S,T) + 3 ε n.                                   (1)

Simply draw k independent training masks and run the given experiment
from scratch on each with fresh private coins. Include all masks,
coins and outcomes in H. They are independent of the test mask.
No single run needs to compute a basis.

## A short description and a packing bound

For fixed masks S₁,…,Sₖ, the tuple of answers as the order varies
takes at most B = (k+1)ⁿ distinct values. Send each label's total
number of wins. These counts determine the answers by the
[scan totals argument](../entropy/SPARSE_PROJECTIONS.md#1-compress-the-changes-to-a-basis).
Indeed take any feasible tuple of bases with those counts and sum
their weights using positions in the true order. The cost equals the
sum of the individual minima. Strict priorities give a unique minimum
in each row, so every row agrees.

For orders π,σ let d(π,σ) be the expected Hamming distance between
their answers on the same random mask. Let D(π,σ) be its empirical
mean on the k training masks. For each fixed pair,

    Pr[D ≤ d − ε n] ≤ exp(−k ε² n/8) ≤ B⁻⁴.                   (2)

Inserting one label into a restriction adds at most one new winner
and displaces at most one old winner. Old rejections persist and
rank cannot decrease. Thus changing one of the kn mask bits changes
D by at most 4/k. The bounded differences estimate gives (2).
For completeness, reveal bits in sequence. Each conditional-mean
increment has mean zero and conditional range of length at most 4/k
by coupling the unseen bits identically. A centred variable of range
length l has log moment generating function at most t²l²/8, since
its second derivative is a tilted variance at most l²/4 and its value
and slope start at zero. Iterating conditional expectations and
optimising the exponential Markov bound gives the stated exponent.

Take a maximal family of M orders separated by more than ε n in d.
Draw two independent uniform indices in it. Given any training masks,
their answer tuples collide with probability at least 1/B by summing
squared bucket masses. Averaging first over masks instead, equality
of indices contributes 1/M and different indices contribute at most
B⁻⁴ by (2). Hence M ≤ 2B. Maximality gives a fixed centre c(π) within
ε n for every order.

## Why arbitrary adaptive experiments are allowed

Here is the crucial coupling inequality. Suppose π and σ each have
a marginal law independent of the training masks, **even if their
joint law depends on all those masks**. Then

    E d(π,σ) ≤ E D(π,σ) + 6 ε n.                               (3)

Union bound (2) over pairs of centres. With failure probability at
most 4/B², every pair has population distance at most empirical
distance plus ε n. Failure costs at most n more. Moving the two
orders to their centres costs 2ε n in population distance and at most
2ε n in expected empirical distance. The latter uses only the two
individual independence assumptions. This proves (3). A union bound
over pairs of arbitrary orders would have introduced a log n factor.

Now draw σ from the posterior given H, independently of the true π
conditional on H. Each of π and σ separately has its original law
even conditional on the masks alone, by the tower property.
Their joint law can depend strongly on those masks. For a fresh test
mask the left side of (3) is twice R(S,H), since two independent
Bernoulli draws disagree with probability twice the variance.
The right side's empirical term is twice the average risk on training
masks given H. Each of these risks is at most R(S,T) since H includes
that run's complete information. This proves (1).

The proof uses the tuple count and the sensitivity to one input coin.
For example it also works for independent three-way minor choices
(delete, contract or retain), reporting only free winners. A change
between deletion and contraction can only remove free winners and
changes their count by at most one. Inserting a free label versus
contracting it is the reversed dual insertion bound. Counts still
decode because each row's minor is specified by its mask.

## Closing the endpoint gap

Use the order and matroid of the reversed dual in the
[endpoint argument](../prediction/PAID_DENSITY.md#equality-forces-an-unpredictable-filter).
There p lies in [1/4,1/2], S has rate p, and Lᵢ(S) tests whether i
raises rank over its cheaper sampled predecessors. Inside S this is
exactly Fᵢ. The previous argument gives

    E Σᵢ |Pr[Lᵢ(S)=1 | S,H] − 1/2| = o(n)

whenever H uses expected O(n) comparisons **before** seeing S.
In particular R(S,H) ≥ pn/4 − o(n) since Bernoulli variance equals
1/4 minus squared deviation from 1/2. For any sample-dependent T
of expected cost O(n), use (1) with fixed ε. Thus

    0 ≤ pn/4 − R(S,T) ≤ 3 ε n + o(n).

Send ε to zero after taking the large-size limit. By Cauchy–Schwarz,

    E Σ_{i ∈ S} |Pr[Lᵢ(S)=1 | S,T] − 1/2| = o(n).               (4)

The comparisons can depend arbitrarily on S. There is no monotonicity
requirement on what they report.

### Outside the sample as well

Give a predictor all of S,T and let gᵢ in [−1,1] be any guesses.
Independently mark each coordinate with probability β in (0,1/2).
Resample the membership coins at marked coordinates to get S'.
Let J be the marked labels present in S'. Conditional on S' we can
simulate the old coins and marks by the same reversible resampling
rule, then run T on S. This is a legal experiment given S'. Hence
by (4),

    E Σ_{i ∈ J} gᵢ (Lᵢ(S')−1/2) = o(n).

The event i ∈ J is independent of S,T and the order, with probability
βp. To replace Lᵢ(S') by Lᵢ(S), sandwich both tests between those
using the intersection and union of the masks. These bounds ignore
the label's own coins and mark. The expected total difference on J
is therefore at most βp times the difference in expected total
survivors at rates l = p−βp(1−p) and h = p+βp(1−p).
Writing Z(t) for that expectation, t Z(t) is expected sample rank
and is nondecreasing. Hence

    Z(l) − Z(h) ≤ (h−l)n/l = O(βn).

Divide by βp and let β tend to zero after the large-size limit.
Choosing gᵢ as the sign of the posterior deviation proves (4) over
**all** labels. This proves the full adaptive form of equation (4)
in PAID_DENSITY without applying its thinning argument to adaptive flags.

## One fixed balanced instance at each size

Use the [two-base conversion](../prediction/PAID_DENSITY.md#converting-the-random-restriction-to-two-bases)
on S. Discard at most one label to make its size even, elongate by
the rounded maximum half-rank deficit, and truncate to half rank.
The construction is determined by S and the public matroid. It changes
o(n) expected membership bits. Thus (4) holds for the balanced answer
as well by the conditional triangle inequality, even if T uses this
new matroid in choosing comparisons.

For every fixed integer C maximise the expected sum of absolute
posterior deviations on each resulting instance over experiments
of conditional expected cost at most Cn. We may optimise separately
for every S, since their combination is an allowed experiment of
cost at most Cn. Equivalently choose within one unit of the supremum.
The average maximum is o(n). Choose C tending to infinity sufficiently
slowly by diagonalisation. With probability tending to one the
balanced size is at least n/8 by concentration. There is therefore
a deterministic choice of S at each sufficiently large index with
size m ≥ n/8 and maximum o(m). Use the induced prior on its internal
order. Every experiment on it can be simulated on the original labels.

Consequently on these **fixed unions of two bases**, every expected
O(m)-comparison experiment leaves

    E Σᵢ |Pr[i wins | transcript] − 1/2| = o(m).

In particular no such experiment predicts more than m/2 + o(m)
membership bits correctly in expectation. For any set U chosen from
the transcript, the expected number of winners inside U differs
from E|U|/2 by o(m). This rules out a positive linear majority for
any auxiliary problem on U with o(m) expected extra winners.
It also gives the near-half rank bound for all cheap prefixes by
the fixed-grid argument in [critical density](../prediction/CRITICAL_DENSITY.md).

This conclusion requires the endpoint hypothesis. We have not proved
that critical fractions must approach it. Marginal unpredictability
alone also gives no bound on mutual information about the entire basis.

## Verification

[Lean](../../LinearMatroid/MaskReplay.lean) checks single-label sensitivity,
the collision inequality, distance transfer arithmetic, the posterior
risk identities and resampling estimate. [Scan totals](../../LinearMatroid/ScanTotals.lean)
checks uniqueness from common counts. Concentration, the probabilistic
couplings, asymptotic transfer and extraction of fixed instances are
written mathematical arguments.
