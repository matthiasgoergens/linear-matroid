# Thin the predictable labels or promote the surprises

[Opposite charges](SIGNED_SQUARE.md) allow both edits on one sample
and raise the sufficient error threshold to 0.1578.

**Theorem.** Suppose that for every known matroid and every strict
weight order we can predict an arbitrary membership mask in expected
linear comparisons with at most **0.15728 n** expected wrong bits.
Then exact minimum basis optimisation takes expected linear comparisons
on every input. Structural computation is free throughout.

The change from [feedback repair](FEEDBACK_SQUARE.md) is small in
numbers (previously 0.157). The useful rule is that the **same table**
can guide either additions or removals. In particular we can discard
some early coins *after* using them to plan the sample. Running both
edits on one sample would need another argument.

## One table and two ways to use it

Use the [feedback notation](FEEDBACK_SQUARE.md#round-and-reference-distribution)
and fix a prior on orders and an arbitrary current mask. Draw early
coins A of rate 1/4 and tickets T of rate 1/9 independently. The
reference sample is their union. Let D be its potential surprise
vector, d the expected number of ones and v the sum of expected
conditional variances given the order and A. A surprise means a
predicted winner loses or a predicted loser wins when forced into
the sample. Potential surprises include absent labels.

As in [replay before tickets](FEEDBACK_SQUARE.md#what-can-be-predicted-before-the-tickets),
train before drawing either set, this time with tolerance 1/30000.
The best decisions given training history H and both sets have error
sum u ≤ 0.15738 n in expectation. Flag j if

    Pr[Dⱼ = 1 | H,A] > 171/616.

Let x be the expected number of flags and Q the expected number of
flagged ones of D. Then

    616Q − 171x ≥ 445(d−u) − 616v.                         (1)

Indeed full decisions with q true and f false positive marks in
expectation have q−f = d−u. Redraw their tickets independently of
the real ones. This loses at most v true marks, by counting directed
one-to-zero disagreements given the order, H and A. The table
maximises the conditional expected score, so achieves at least
616(q−v) − 171(q+f), proving (1).

Choose one of the following policies before drawing the coins.
Both keep every ticket. Use fresh independent edit coins.

* **Thin.** Remove each unflagged member of A with probability 3/20
  before taking the union with T.
* **Promote.** Add each missing flagged label to A with probability
  1/4 before taking the union with T.

Use the resulting sample for the first solve and pass all sampled
surprises and tickets to the corresponding side solves as in
[thinned repair](THINNED_SQUARE.md). For paid volume P, residual m
and corrected mistakes h write L = 4n − E[9P + 4m − 32h].

## Why the removals are safe

Condition on the order, H and all coins off label j. Its own flag
is fixed. Let l and r be its final potential surprise with its early
coin off and on respectively. Then l ≤ r. Turning on the early coin
can only lower flags on the same side and raise flags on the opposite
side, by the greedy prefix test on each order. In **both** policies
inclusion is increasing in the flag at fixed edit coins. Thus j gets
fewer competitors and more help. The training posterior is independent
of the early coins before they are drawn.

Write i for conditional inclusion probability, b for conditional
potential surprise probability and y for the probability of both.
By the [ticket calculation](FEEDBACK_SQUARE.md#third-policy--act-on-the-early-coins)
we can lower bound L by summing and averaging the last column.

| Label | i | y | Lower bound on 9(1/3 − i + 4y − 4b/3) |
| --- | --- | --- | --- |
| unchanged | 1/3 | l/12 + r/4 | 0 |
| thinned group | 3/10 | l/12 + 13r/60 | 3/10 − 4y |
| promoted group | 1/2 | l/4 + r/4 | 12y − 3/2 |

Here b = (3l+r)/4 and y ≥ ib in every row. In the thinning row
an early member stays with probability 17/20 + (3/20)/9 = 13/15.
In particular b ≤ 9y, giving E m ≤ 8 E h for every fixed order.

With the flag set frozen on each realisation, removing only unflagged
labels cannot increase the number of **sampled** unflagged surprises.
Reverse the removals one by one. An insertion displacing a same-side
surprise is itself a surprise, and an opposite-side change only helps.
The same insertion argument applies to the promoted group. Before
edits each label's reference surprise and flag ignore its own coins.
Consequently the expected sums of y over the edited groups are at most
(d−Q)/3 for thinning and at least Q/3 for promotion. Hence

    Lthin ≥ 3(n−x)/10 − 4(d−Q)/3,
    Lup   ≥ 4Q − 3x/2.

## Mixing and recursion

Use weights 100 for thinning, 18 for promotion and 83 for the
[reference victim policy](FEEDBACK_SQUARE.md#two-preliminary-policies).
The latter earns at least 9s with 17v² ≤ 18sd. Squaring gives
616v ≤ 2241s + 45d. This explains the flag threshold above.

    201 L ≥ 30n − 400d/3 + (616Q−171x)/3 + 747s
          ≥ 30n − 445u/3 ≥ 6.65n.

As in [the finite game](FEEDBACK_SQUARE.md#finishing-on-every-order),
cap training with fallback to the reference policy, apply minimax
and round the mixture, allowing total loss 0.01n in 201 L. The
pure tables must ignore their own coin and obey the two monotonicities.
These conditions ensure the residual bound on every order even when
the table was designed for a different prior.

Repeat on the residual with inherited guesses. Expected scan volume
is at most n+8k for k initial errors. Keeping just the first saving
and telescoping bounds total expected requested volume R by

    201 · 9R + 6.64n ≤ 201(4n+32k).

With fresh predictions at each requested solve the expected child
volume is therefore at most (1−1/200000)n. Summing generations gives
the claim. No predictor satisfying the hypothesis is supplied here.

[Lean](../../LinearMatroid/TwoRates.lean) checks the two conditional
charges, aggregation from the group inequalities, ghost loss, variance
trade, mixture and contraction margin. The matroid arguments, replay
and finite game are written proofs. The [enumeration](../../scripts/check_feedback_square.py)
checks both policies on every starting mask of two four-label examples
under a three-order prior (41,472 thinning and 80,064 promotion cases).
