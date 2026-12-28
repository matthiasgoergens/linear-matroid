# Opposite charges let us edit both sides of a random minor

[Replaying the ticketed outcome](TICKET_REPLAY.md) raises the sufficient
error rate to 17.4% by recomputing affected side decisions.

**Theorem.** A predictor with at most **0.1578 n** expected wrong
membership bits on every order of every matroid, using expected
linear comparisons, suffices for exact expected linear comparisons.
Predictions can be arbitrary masks. This is a conditional result.
We do not have such a predictor for general matroids.

The gain over [two separate edits](TWO_RATES.md) is modest. The
useful rule concerns what happens to a random minor if one promotes
some labels and thins others simultaneously. In a
[single restriction](../sampling/JOINT_TILT.md) the number of included
low winners cannot rise. For a mixed minor a promoted outsider may
also cause a low row to lose. **Count high surprises minus low
surprises.** The added outsider pays for the changed row. Choosing
two rates whose reciprocals sum to six puts exactly these opposite
coefficients in the repair bound.

## Pilot and tickets

Use [the three requests](THINNED_SQUARE.md#one-round-with-three-exact-requests).
Fix any current predicted mask, calling predictions rows and the
rest outsiders. In the first request unsampled rows are contracted
and unsampled outsiders deleted. A surprise is a losing row or
winning outsider in this minor. Its potential bit is the result if
the label is forced into the sample. Pass all sampled surprises and
all tickets on the corresponding side to the two side requests.

Draw independent early coins A at rate 53/224 and independent tickets
T at rate 1/9. The pilot S = A ∪ T has rate p = 9/28. Let D be its
potential surprise vector and d its expected sum. For a prior on
orders π put v = Σ E Var(Dᵢ | π,A), varying only tickets.

As in [feedback repair](FEEDBACK_SQUARE.md#what-can-be-predicted-before-the-tickets),
use decision replay with sufficiently small fixed tolerance to train
a history H before the coins. The predictor on the pilot minor
makes at most 0.1578 pn expected errors on included labels. The best
decisions given H,A,T therefore have expected error count u ≤ 0.1579 n
on all potential bits. Indeed the posterior ignores the label's own coins and the
included count is p times the full count.

Mark a label high when Pr[Dᵢ = 1 | H,A] > 343/1296. Write x for the
expected high count and Q for the expected sum of D over high labels.
With C = 162/49 and K = 7/8 the threshold is K/C. Thus

    C Q − K x ≥ (C−K)(d−u) − C v.                            (1)

For the proof make full decisions with independent ghost tickets.
Before redrawing, expected true and false marks q,f satisfy q−f=d−u.
Redrawing can lose at most v true marks by the directed disagreement
calculation. High flags maximise the conditional score and C ≥ 2K,
so C(q−v)−K(q+f) suffices.

## One signed edit

Freeze the flags. Retain low early members with probability 91/106,
keep all high early members and add each absent high with probability
17/171, independently. Finally include every ticket. The two final
rates conditional on the other early coins and H are

    a = 7/24 for low,       b = 7/18 for high.

Let P be total paid size, m residual size and h fixed mistakes.
Write L = 4n − E[9P + 4m − 32h]. For a label let i be final inclusion
probability, w potential surprise probability after editing and y
the probability of both. The [ticket identity](FEEDBACK_SQUARE.md#third-policy--act-on-the-early-coins)
gives the contribution lower bound 9(1/3−i+4y−4w/3) to L.

Condition off the label's own early, edit and ticket coins and fix
the order and history. Its flag ignores its own early coin. Turning
that coin on can only lower flags on its side and raise flags on
the opposite side. At fixed edit coins both edits are monotone in
the flag. Thus the label's final potential bit can only increase
as its early coin turns on. Conditional inclusion also increases.
Consequently y ≥ iw and w ≤ 9y. The contribution is at least

    3/8 − (36/7)y   for low,        (36/7)y − 1/2   for high.

On each realisation the number of sampled high surprises minus
sampled low surprises cannot decrease from the pilot to the edited
sample. Add one high at a time. If unsurprising, no old bit changes.
Otherwise it adds one and changes at most one old bit by the
single-insertion rule, using the reversed dual for a released row.
Similarly inserting a low cannot increase the difference, so deleting
a low cannot decrease it. Overlap with tickets simply skips an edit.

The pilot signed count has expectation p(2Q−d) by independence from
each label's own coins. Summing gives

    L_edit ≥ 3n/8 − K x + (81/49)(2Q−d).                     (2)

## Paying for unseen tickets

Use a second policy solving the unedited pilot with
[single-insertion savings](PILOT_SQUARE.md#first-policy--find-victims)
of expected size s. The same ticket calculation at rate p gives

    L_pilot ≥ 3n/28 − 3d/7 + 9s,        17v² ≤ 19sd.          (3)

For the second inequality, count absent tickets whose insertion
changes a potential bit. A ticket on an early member does nothing.
The expected sum of multiplicities is at most (1−p)d/p = 19d/9
since each insertion changes at most one other included bit and
only when surprising. Each affected position ignores its own coins,
and its own ticket suffices to save it from the relevant side solve,
so the sum of probabilities of positive multiplicity is at most 9s.
Apply the [rate 1/9 Boolean inequality](FEEDBACK_SQUARE.md#two-preliminary-policies)
conditional on the order and early coins and use Cauchy–Schwarz.

Squaring gives C v ≤ (387/40)s + (311/980)d. Combining (1)–(3),

    40 L_edit + 43 L_pilot ≥ 83 · 0.051 n.

Mix in those proportions. As in the [finite game](FEEDBACK_SQUARE.md#finishing-on-every-order)
cap preliminary training, use the pilot as fallback and apply minimax,
allowing 0.001 n loss. Round volume is bounded and the cap is a
constant times n. Restrict tables to own-coin independence and the
stated monotonicities. Then w ≤ 9y on every order, so the ticket
identity still gives E m ≤ 8 E h for each strategy.

Repeat with inherited guesses on residuals. For k initial errors the
expected scan volume is at most n+8k by summing the residual bounds.
Keeping just the first saving gives total expected requested size R
with 9R + 0.05n ≤ 4n + 32k. Averaging over a fresh predictor gives
E R ≤ (1−1/30000)n. Use fresh predictions on all requested solves.
Summing expected sizes by generation proves the theorem.

[Lean](../../LinearMatroid/SignedSquare.lean) verifies the signed
one-step arithmetic, both conditional charges, ghost estimate,
variance trade, mixture and recursion margin. The single-insertion
rule, probabilistic assembly and minimax argument here are written
proofs. [Enumeration](../../scripts/check_feedback_square.py) checks
130,464 weighted cases of the simultaneous edits with three orders,
two four-label examples and all initial masks. It checks the signed
inequality pointwise and the saving after averaging.
