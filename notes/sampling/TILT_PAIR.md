# Converting weak predictions into certified progress

[Replay on uncertain labels](TRIM_REPLAY.md) gives a stronger bound when a predictor works on arbitrary minors.

[Selective edits](SELECTIVE_TILT.md) charge a small confident group according to its own size on the exact record prior.

[Editing both groups together](JOINT_TILT.md) gives a stronger sample
bound and a two-base retention criterion.

[Shared padding](../structure/SHARED_PADDING.md) transfers prediction accuracy with
arbitrarily small loss even when almost every half is a basis.

[Single insertions](MASK_BOUNDARY.md) certify additional losers
whenever two independent filters disagree on many labels. At the
paid endpoint one solved sample predicts every fresh sample with
sublinear expected error.

A predictor that beats a fair coin on two-base instances would move
the [paid density](../prediction/PAID_DENSITY.md) bound strictly below 3/4.
The gain is quadratic in the prediction advantage. This works even
when the predictor needs to see its entire input before choosing any
comparisons.

**Hypothesis.** On every matroid partitionable into two bases, predict
the membership bits of the minimum basis with at least (1/2+β)m
correct in expectation on every order of m labels, using expected
O(m) comparisons. Here β > 0 is a fixed constant. There is no
feasibility condition on the predictions. Supplied bases can be found
by unweighted search.

**Conclusion.** Fix any rational a in [1,2], put p = 1/(2a), and
charge a per label for one exact recursive call. On any n-label
matroid of corank k we can certify a set W of winners using expected
linear ordinary comparisons and one such call of size Q, with

    E[|W| − a Q] ≥ n/2 − k/p + (β²/16 − ε)n                  (1)

on every order, for any fixed ε > 0. The first two terms alone are
the usual dual sampling guarantee. Every label reported is correct
on every run. If we assume the prediction hypothesis directly on all
matroids the improvement term becomes β²/4 − ε.

For a = d/(d−1) the [critical rank fraction](../prediction/PAID_DENSITY.md) under
failure must therefore obey

    θ_d ≤ 1 − 1/(4a) − β²/(32a).

Indeed above that floor choose ε small enough to make (1) positive
by a linear margin. For large fixed d this is strictly below 3/4.
Conversely, if the upper bound is approached along a sequence d → ∞,
no such β exists. The [earlier endpoint theorem](MASK_REPLAY.md)
also gives fixed hard priors in that limiting case.

We have neither proved the weak prediction hypothesis nor made the
bound reach 1/2. The quantitative reduction and the transfer below
do not assume any hard priors.

## 1. A balanced predictor loses at most half its advantage

For an arbitrary matroid on m labels make the [density cut](../projections/PARTIAL_STEP.md#choosing-a-direction-without-comparisons)
A maximising |A|−2r(A). Work on both parts. On the complement take
the contraction by A, predicting global winners. On A take the dual
of the restriction to A in reversed order, predicting global losers.
In each part every subset has rank at least half its size and local
winners are correct in the chosen direction.

In a part of size u take the direct sum of two copies, using identical
orders and a public order between copies. Truncate the sum to rank u.
Every subset still has rank at least half its size, so this is a
two-base instance by matroid partition. Its answer F consists of the
first u winners of the sum. In particular F is contained in H, the
two copies of the desired global bits in this part's orientation.

Let P predict F. Toss a fair coin to choose between P and predicting
all ones. For every realisation the two numbers of correct bits
against H sum to at least

    correct(P,F) − |H outside F| + |H| = correct(P,F) + u.

Project a uniformly random copy back to the part, undoing its polarity.
This gives at least (1/2+β/2)u expected correct bits. Summing the two
parts proves the claim. No artificial copy needs an independent key.

## 2. Replay for decisions, including absolute error

Fix any prior on orders. Let S be an independent product mask and
F the basis indicator of its restriction, zero outside S. Consider
any experiment that sees S and makes C expected comparisons. We
want its expected number of correct membership guesses on S, up
to ηn, using comparisons made **before** seeing S.

In fact for any fixed η > 0 there is one preliminary experiment H,
of expected cost O_η(C), such that **every** additional experiment
T of expected cost at most C given H and S satisfies

    E Σᵢ (Pr[Fᵢ=1 | H,S,T] − Pr[Fᵢ=1 | H,S])² ≤ η² n.          (2)

The budget for T is averaged over H as well. H can depend on the
prior, matroid, mask law and budget. The assertion concerns posterior
membership estimates. It need not preserve the value of learning an
arbitrary function of the whole answer.

**Proof.** Measure uncertainty by expected total conditional bit
variance on a fresh S. Start with no observations. If (2) fails,
choose a violating experiment. Its expected decrease of uncertainty
is the left side, by conditional variance. Apply [mask replay](MASK_REPLAY.md#the-experiment)
with accuracy η²/6 to this experiment conditional on the current
history. Use the same number of training masks for each history
and integrate the conditional comparison bills. The training block
costs at most kC, for k from the replay theorem, and lowers fresh
uncertainty by at least η²n/2. All training uses the same real
order and new independent masks. Initial uncertainty is at most n/4,
so after at most 1+1/(2η²) blocks no violation is possible.
The choices require only unweighted computation on finite comparison
trees. If desired use rational input data and strict violation tests.

By Cauchy–Schwarz the expected total absolute movement is at most ηn.
The best bit decision at probability q has success 1/2+|q−1/2|,
which is 1-Lipschitz. Thus the preliminary posterior followed by
free decisions on S loses at most ηn correct guesses relative to the
original learner. The latter could simply ignore H. This strengthens
the single-block squared-error guarantee for this purpose.

## 3. Which way to change the sample?

Work on the reversed dual, of rank k. Use the predictor from section 1
on an independent rate-p restriction S. It has expected advantage
at least βpn/2 over guessing fair bits inside S. Use section 2 to
move all comparisons before S. Write Lᵢ(S) for the test that i
increases rank over its cheaper sampled predecessors, and put

    qᵢ = Pr[Lᵢ(S)=1 | H,S],       B = E Σᵢ |qᵢ−1/2|.

The sum in B includes unsampled labels. Each qᵢ ignores its own coin
since the order law given H is independent of S. Inside S the test
is precisely local membership. Hence pB ≥ βpn/2 − ηn. Fix any
0 < b < β/2 and take η small enough that B ≥ bn.

Call i low when qᵢ ≤ 1/2, high otherwise. As more labels are sampled
each qᵢ can only decrease. Let m be expected low count, z expected
total survivors and L expected survivors among the low labels. Then

    B = m/2 − L + (z−L) − (n−m)/2.

For 0 < δ ≤ p/2 consider two policies, each starting at S.

* **Down.** Remove sampled low labels independently with probability
  δ/p. Let D be expected total survivors after the change.
* **Up.** Add absent high labels independently with probability
  δ/(1−p). Let U be expected total survivors after the change.

Only run the chosen policy. Buy the exact dual optimum on the resulting
sample and [filter](SAMPLE_CUT.md) the whole ground set using it.
The rejected labels are certified original winners. Since each flag
ignores its own initial coin, the net expected scores are

    s_D = n/2 + aδm − D,       s_U = n/2 − aδ(n−m) − U.

### Feedback helps in both directions

Condition on the true order, H, and all coins except the initial and
modification coins at i. Turning i on in the initial sample can only
remove other final labels, in either policy. In the up policy this
happens because fewer other labels can be high. Consequently the
conditional survival bits u,v when i starts off and on satisfy u ≤ v.
The survival bit does not depend on i's own modification coin.

The final inclusion and survival indicators at i thus have nonnegative
conditional covariance. Indeed for an addition probability r the
expected product is pv+(1−p)ru, exceeding the product of means by
p(1−p)(1−r)(v−u). For retention probability r in the down policy
the difference is p(1−p)r(v−u).

Sum over labels. Included survivors count sample rank, at most k.
Down gives weight p−δ to low and p to high. Its high survivors
include the original high survivors. Up gives weight p+δ to high
and p to low. Its low survivors are a subset of the old low ones.
Thus

    (p−δ)D + δ(z−L) ≤ k,       (p+δ)U − δL ≤ k.

Substitute the scores and add. The original survivor count cancels
from the error terms, leaving exactly the prediction advantage.

    (p−δ)s_D + (p+δ)s_U ≥ pn − 2k + δB − aδ²n.

Choose the policies with probabilities (p−δ)/(2p) and (p+δ)/(2p).
With δ=b/(2a) the expected net score is at least

    n/2 − k/p + b²n/4.

For example a learner giving 60% correct bits on all matroids allows
an improvement arbitrarily close to 0.0025n. No conditional accuracy
promise for a particular sample, label or order was needed here.

## 4. Removing the prior

Take b sufficiently close to β/2. The preceding experiment has the
claimed mean score with some slack, and expected ordinary comparison
cost at most C' n uniformly over priors. To apply finite minimax one
can cap the preliminary comparisons before making the paid call.
Abort and return nothing on passing 4(C'+1)n/ε ordinary comparisons.
The mean score lost is at most εn/4 by Markov since the positive
score is at most n. Choose b and the replay tolerance with this slack
reserved. The final filtering can always be done with fresh coins
in expected O(n) comparisons on each order, outside this preliminary
cap. It has a deterministic outcome. Thus the finite game need only
choose comparisons and the final sample or an abort. The payoff is
the actual number of filter rejections minus a times the sample size.
Every prior admits the bound, hence one mixture guarantees it on each
order. Free search suffices and another arbitrarily small slack can
pay for rational rounding. An abort counts as an empty call with
no reports.

## 5. A quantitative hard instance without assuming a learner

Fix d and take the [paid critical priors](../prediction/PAID_DENSITY.md), assuming
failure of linear optimisation. Write g = 1−p/2−θ_d ≥ 0. On this
sequence **every** experiment of expected O(n) comparisons given
the full dual sample has expected advantage on its sampled bits at
most

    pn √(8 a g) + o(n).

Indeed if the normalised advantage exceeds √(8 a g) by a fixed
amount on a subsequence, take b strictly between these values in
section 3. The replay and sampling policies give expected net score
per label at least b²/4 − g/p − o(1), strictly positive since
2ap = 1. This contradicts the paid bound for correct reports.
No minimax step is needed in this direction. Here and below an
asymptotic upper bound means a bound on the limsup.

One can also extract a sequence of **fixed two-base instances** on
which every expected linear experiment has normalised advantage at
most 2√(8 a g) in the limit. Apply section 1 separately on each
sample. For each of its two doubled and truncated parts allow the
best experiment with expected cost at most C times its own size,
for a fixed C. Their advantages in correct bit counts, summed and
divided by four, lower bound the advantage on the restriction.
The experiments may depend on the part, the sample and the induced
prior. Their total expected cost is at most 2Cpn. Hence the average
of the two normalised advantages, weighting each part across all
samples by its size, is at most 2√(8 a g) + o(1).

Let C grow sufficiently slowly by diagonalisation. The fraction of
weight in parts of bounded size vanishes, since there are only two
parts per sample and the expected doubled size is 2pn. Discard parts
of size below √n and choose one of the rest attaining at most the
remaining average. Its induced prior and matroid now resist all
experiments of any fixed linear cost, including ones designed for
that particular instance. This estimate is informative for small g.
At g = 0 it recovers the fixed-instance conclusion of mask replay.

## Checks

[Lean](../../LinearMatroid/TiltPair.lean) checks the balanced proxy bit
inequality, replay telescoping and decision loss, the addition
covariance, the paired score inequality and optimisation arithmetic.
The repeated conditional experiment, summation of probabilities and
minimax are written arguments. [Exact checks](../../scripts/check_tilt_pair.py)
enumerate both policies on four-label binary examples with three
order laws and three rates, including parallel labels and loops.
They test the covariance charge, expected sample rank and final score
in 630 cases. These are checks of the policies, not a general predictor.
