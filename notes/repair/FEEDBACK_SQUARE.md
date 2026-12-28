# Reuse the first coins when choosing a sample

[Thinning by the same flags](TWO_RATES.md) raises the sufficient threshold to 0.15728.

**Theorem.** A predictor making at most **0.157 n** expected membership
errors on each order of each matroid, in expected linear comparisons,
suffices for exact Las Vegas optimisation in expected linear comparisons.
The predicted mask can be arbitrary. This raises the [pilot
threshold](PILOT_SQUARE.md) from 15.65% to 15.7%.

Here is the difference. Instead of using one random minor to design an
independent sample, expose some of the sample's coins early. Choose
additional labels using the probabilities of surprises *given those
coins*. The feedback has a favourable sign on both sides of a matroid.
Holding back the remaining coins keeps the final filtering argument
valid. This costs a distributional argument with unbounded unweighted
computation.

## Round and reference distribution

Fix the current mask B on n labels. Use the [three paid
requests](THINNED_SQUARE.md#one-round-with-three-exact-requests).
The first sample releases sampled rows of B and restores sampled
outsiders. A surprise is a losing sampled row or winning sampled
outsider. The two side requests keep all surprises and all ticketed
labels on the side they sample. Write P for total paid volume, m for
residual size and h for mistakes fixed. Measure savings by

    L = 4n − E[9P + 4m − 32h].

Start with independent sets A of rate 1/4 and T of rate 1/9, one
independent coin per label in each. T contains the tickets. The
reference sample is A ∪ T, of rate 1/3. Define Dⱼ to be the surprise
bit when forcing j into the reference sample. It ignores both coins
at j. Take any prior on strict orders π. Put

    d = Σ E Dⱼ,       v = Σ E Var(Dⱼ | π,A).

Only the tickets contribute to this variance.

## Two preliminary policies

* **Reference with single insertions.** As in [the victim
  argument](PILOT_SQUARE.md#first-policy--find-victims), save s
  expected paid labels, giving L ≥ 9s. This time **17v² ≤ 18sd**.
  Indeed condition on π,A. For each j count absent tickets whose
  addition flips Dⱼ. This count is exactly the old count of absent
  primary flips, since a ticket on A does nothing. The sum of its
  expectations is at most 2d and the sum of its positive probabilities
  at most 9s, **after** averaging over A. In the cited Boolean induction
  use √17 times variance for rate 1/9. The zero-slice check is
  306a(1−a)+17(a−b)² ≤ 81 for slice means a,b, by testing b=0,1.
  Cauchy–Schwarz over samples and labels proves the claim.
* **Lower all rates.** Use primary rate 3/10 and ticket rate 1/9
  inside it. The sum of potential surprise probabilities is now at
  most 10d/9 by [monotonicity of sampled surprises](PILOT_SQUARE.md#second-and-third-policies--change-the-rates).
  Thus L ≥ 3n/10 − 4d/3 by the pilot charge identity.

## What can be predicted before the tickets?

Obtain a preliminary comparison transcript H **before drawing A,T**.
The [replay lemma for decisions](../sampling/TILT_PAIR.md#2-replay-for-decisions-including-absolute-error)
with tolerance 1/10000 gives H of expected linear comparison cost
such that, given H,A,T, the best guesses of all Dⱼ have expected
error sum u ≤ 0.1573 n.

Here are details of this use of replay. Train on independent primary
samples and predict ordinary free basis indicators, zero off sample.
The [packing argument](../sampling/MASK_REPLAY.md#a-short-description-and-a-packing-bound)
applies unchanged to these mixed minors. For fixed masks the counts
of wins per label determine the answers by uniqueness of each minimum
basis in its own fixed minor. A mask flip changes at most two free
bits by single insertion for outsiders and dual insertion for rows.
These are the two matroid properties needed there. On sampled rows
complement decisions to predict surprises. The assumed predictor on
the first minor has expected error at most 0.157 n/3. Replay loses
at most n/10000 on sampled labels. The posterior for Dⱼ ignores j's
coins since H precedes the draw, so the expected error over all
labels is exactly three times the sampled error for posterior decisions.

Flag j when Pr[Dⱼ=1 | H,A] > 1/3. Let x count expected flags and Q
expected flagged reference surprises, **including unsampled labels**.
Then

    3Q − x ≥ 2(d−u) − 3v.                                      (1)

Indeed, first use full posterior majority guesses, marking predicted
surprises. If expected true and false marks are q and f then
q−f = d−u and 2q−f ≥ 2(d−u). Now make those marks with independent
ghost tickets sharing A and H. Expected mark count is unchanged.
The expected loss in true marks is at most the expected count of
directed changes from a ghost one to a real zero, exactly v by
conditioning on π,A,H. The stated flags maximise the expected score
3Q−x given H,A, so do at least as well.

## Third policy — act on the early coins

Add each flagged label missing from A independently with probability
1/6. Then include all tickets. Use this enlarged primary sample, with
no extra victim tests. Write Iⱼ for final inclusion, D′ⱼ for potential
surprise on that sample and Vⱼ for final filter survival before fixing
mistakes. For one label abbreviate i = E Iⱼ, y = E[Iⱼ D′ⱼ], b = E D′ⱼ.

The contribution to the diagonal count z of the [thinned
square](THINNED_SQUARE.md#filtering-with-a-biased-sample) has expectation

    y + E[Vⱼ−D′ⱼ]/9.

To see this condition on everything but the label's ticket. If D′ⱼ
is one it always survives and counts in z precisely on inclusion.
Otherwise changing the ticket leaves every other first decision and
the label's final test unchanged. Only a ticket can make it count.
The choice of flags must not inspect the tickets. Expected paid size
per label is at most i + b + (1−b)/9. Substituting z ≤ h and
m = Σ Vⱼ − h gives

    L ≥ 9 Σ (1/3 − i + 4y − 4b/3).                            (2)

**Feedback inequality.** Condition on the order, H, and all coins off
j, leaving its early, promotion and ticket coins fresh. Use conditional
i,y,b in (2). Its own flag is fixed. Turning on the early coin at j
can only decrease the other flags on its side and increase those on
the opposite side. Indeed each order separately has this monotonicity
by the greedy prefix test, and the posterior on orders given H does
not depend on A. Thus the final sample off j loses same-side competitors
and gains opposite-side labels. Both changes can only increase D′ⱼ.
For outsiders this means fewer other outsiders and fewer contracted
rows. For rows use the reversed dual.

It follows that y ≥ ib. Explicitly D′ⱼ has values l ≤ r as the early
coin goes from off to on. Inclusion probabilities are w and 1, where
w is 1/9 unflagged or 7/27 flagged. The covariance is
(1/4)(3/4)(1−w)(r−l). For an unflagged label i=1/3 and its term in
(2) is nonnegative. For a flagged label i=4/9 and the term is at
least 9y−1.

For each realisation, only flagged labels were added to the reference
sample. This cannot reduce the number of sampled surprises within
the flags. Before additions that count has expectation Q/3 by own-coin
independence. Thus the third policy earns L ≥ 3Q−x, as required.
Also y ≥ b/9 gives E m ≤ 8 E h for this policy as for the others.

## Finishing on every order

Mix the policies with weights 200, 173 and 126. The variance bound
implies 378v ≤ 1800s + 64d/3 by squaring. Consequently

    499 L ≥ 1800s + 519n/10 + 64d/3 − 252u − 378v ≥ 12.2n.

For precision in removing the prior, cap preliminary training at a
sufficiently large constant times n comparisons and use the reference
policy on overflow. Markov's inequality and bounded round volume
(P ≤ 3n, m,h ≤ n) allow loss less than 0.05n in **499 L**. For fixed
matroid and B the game is finite. Pure strategies are capped comparison
trees choosing a table of flags indexed by A at a leaf, or one of
the two preliminary policies. Restrict flag tables to the own-coin
independence and monotonicity used above, so E m ≤ 8 E h holds on
every order for every strategy. All sample coins are internal to the
chosen policy. Payoffs use the mathematical answers to the three
requests. Minimax and rational rounding give 499 L ≥ 12.1n on each
order. Unweighted search suffices. Equivalently apply minimax first
on rational priors and use continuity of the finite game.

Repeat on the residual with the inherited mask. As in [thinned
repair](THINNED_SQUARE.md#why-it-terminates), total expected scan
volume is at most n+8k for k initial errors. Retaining just the
first saving gives expected total requested size R with

    499 · 9R + 12.1n ≤ 499(4n + 32k).

At E k ≤ 0.157 n this gives E R ≤ (1−1/40000)n. Fresh predictors
at all paid calls and the usual summation over generations prove
the theorem. The predictor is used directly in training, without
any call to the exact solver.

[FeedbackSquare.lean](../../LinearMatroid/FeedbackSquare.lean) verifies
the slice inequality, charge, conditional feedback, directed loss,
mixture and final margin. Replay, monotonicity of the flags, the
conditional variance induction and minimax assembly are written proofs.

[Small exact checks](../../scripts/check_feedback_square.py) construct posterior flags
for a three-order prior, verify their monotonicity and enumerate 67,200
weighted outcomes for the feedback policy across all initial masks on
two four-label examples. The check uses direct rank scans and does not
test the existence of a predictor.
