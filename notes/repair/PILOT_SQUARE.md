# Predict on one minor to choose another

[Reusing the early coins](FEEDBACK_SQUARE.md) raises the threshold to
157/1000 with a distributional sampling rule.

A fresh predictor with at most **313n/2000** expected wrong membership
bits on every order suffices for exact expected linear comparison
optimisation on arbitrary matroids. This improves [thinned
repair](THINNED_SQUARE.md) from 15.625% to 15.65%. The main point is
a way to use a predictor **inside** a repair round. If a trial minor
tells us little about the next one because the answer is sensitive
to the sample, single insertions give a saving instead.

Use strict cheap-first priorities, with all unweighted work free.
We condition on the input order and any prediction B already made.
No independence among its errors is assumed.

## Vary the first rate while fixing the ticket rate

Use the [three requests](THINNED_SQUARE.md#one-round-with-three-exact-requests)
unchanged except for their coins. Independently give label j one of
three states, absent, bare or ticket, of probabilities

    1−pⱼ,    pⱼ−1/9,    1/9.

The first sample consists of all bare and ticket labels. Unsampled
rows in B are contracted, unsampled outsiders deleted. Call the
result F₀. A sampled row losing or sampled outsider winning is a
surprise. Keep all surprises and all tickets for the two side requests.
Rates are fixed before this draw.

For each j let Dⱼ be the surprise indicator if forced into the first
sample, ignoring its own coin. These are precisely the first filter
survivors, using the dual orientation for rows. Let Vⱼ denote final
filter survival before removing certified mistakes. The [two coin
cases](THINNED_SQUARE.md#filtering-with-a-biased-sample) still apply.
If Dⱼ is one, j passes the final filter regardless of its coin.
Otherwise its inclusion does not change the other first decisions, so
its final test is also independent of its coin. Write z for winning
outsiders in F₁ plus losing free rows in F₂. Then

    E z = Σ E[pⱼ Dⱼ + (Vⱼ−Dⱼ)/9].

The three paid sizes together cost at most
Σ E[pⱼ + Dⱼ + (1−Dⱼ)/9], less any extra fixings. Write P for actual
paid size, h for the number of mistakes fixed, m for residual size.
As before z ≤ h and m = Σ Vⱼ − h. Hence the expected saving satisfies

    L = 4n − E[9P + 4m − 32h]
      ≥ 9 Σ (1/3−pⱼ)(1−4 E Dⱼ) + 9s,                       (1)

where s is expected extra savings in paid labels. All expectations
in (1) use the actual rates. We will mix three policies. In the
following, d = Σ E Dⱼ and v = Σ Var Dⱼ always refer to the **reference**
law with all rates 1/3.

## First policy — find victims

Use the reference law. In F₀ try inserting every missing outsider
separately. Any sampled winner evicted in any test loses in F₂ if
still free there. Restoring all outsiders and contracting more rows
preserves the rejection. A victim that is an outsider was counted
in the first survivors. A row victim was counted if it got a ticket,
conditionally with probability 1/3. Save those labels from the paid
F₂ solve. Apply the dual operation releasing single absent rows to
save labels in F₁. The [batched fundamental circuit tests](../sampling/MASK_BOUNDARY.md)
cost expected O(n) comparisons. The fixings are local to these solves.

For a first sample let Hⱼ count absent coins whose addition flips Dⱼ
in either direction. It ignores j's own coin. If j is sampled and
Hⱼ > 0, it is one of the victims above. Indeed adding a competing
outsider can only remove an old winner, and releasing a row can
only turn a free loser into a winner. Each addition flips at most
one other sampled bit, and can do so only if the added label is
itself a surprise. Counting distinct victims and then flips with
multiplicity gives

    Σ Pr[Hⱼ>0] ≤ 9s,       Σ E Hⱼ ≤ 2d.

For a Boolean function f of independent rate-1/3 bits, with H counting
absent flips that change f, we have √5 Var f ≤ E √H. Here is a
version of the [boundary induction](../sampling/MASK_BOUNDARY.md) allowing either
sign. Split on the first bit with slice means a,b and write
w(a)=a(1−a). On the zero slice the first bit adds a Boolean whose
expectation is at least |a−b|. By the triangle inequality for the
mean of the vector (square root of remaining count, change bit) and
induction, the mean square root there is at least

    √(5w(a)²+(a−b)²) ≥ √5 (w(a)+(a−b)²/3).

Squaring uses 30w(a)+5(a−b)² ≤ 9, checked at b=0,1 by convexity.
On the one slice use induction unchanged. Averaging gives the claim
by total variance, starting at constant functions. Cauchy–Schwarz
over labels and samples now gives

    5v² ≤ 18sd,       60v ≤ 750s + 5d.                       (2)

The second inequality follows by squaring. This policy earns L ≥ 9s.

## Second and third policies — change the rates

For any fixed group J, adding a member to the sample cannot reduce
the number of sampled surprises **within J**. If an outsider loses
on insertion nothing changes. If it wins it pays for the at most
one old surprise lost. Releasing rows is dual. Thus when only the
common rate on J increases, that rate times the sum of the group's
potential surprise probabilities cannot decrease. Couple the primary
coins by common uniforms. The ticket status is irrelevant to D.

**Lower all rates to 5/16.** The new sum is at most 16d/15 by this
observation. Equation (1) gives L ≥ 3n/16 − 4d/5.

**Raise marked rates to 2/3.** Draw a separate reference sample.
Run the cheap predictor on its first minor and mark precisely the
sampled labels predicted to be surprises. Let u be three times the
expected number of prediction errors on this pilot. The predictor
hypothesis gives u ≤ 313n/2000. The pilot uses no paid requests.

Against an independent reference draw, write Q for expected true
marks (marked and Dⱼ=1) and F for expected false marks. Each pilot
coin is independent of its own potential bit in both draws. Thus the
expected number of disagreements between the two D vectors on pilot
sampled labels is 2v/3. By the triangle inequality the expected
number of false marks plus missed surprises there is at most
(u+2v)/3. Consequently Q−F ≥ (d−u−2v)/3.

Conditionally on the marks, raise just their rates on a fresh sample.
The expected marked potential count is at least Q/2 after averaging,
by group monotonicity. In (1) only marked labels contribute. Hence

    L ≥ 3(4Q/2 − (Q+F)) ≥ d−u−2v.

No comparison transcript has to predict a sample that depends on it.

## Combining the policies

Choose with respective weights 200, 75, 72. By (2),

    347 L ≥ 1800s + 225n/16 − 60d + 72(d−u−2v)
          ≥ 225n/16 − 72u.

This is positive on nonempty inputs. Repeat on the residual using
the inherited mask, drawing fresh pilots where called for. Sum the
conditional bounds to finite depth. The h counts sum to at most the
initial error k, and E m ≤ 8 E h by the fixed ticket rate and z ≤ h.
Thus expected scanned volume is at most n+8k. Keeping just the first
round's extra saving gives total expected paid volume R satisfying

    347 · 9R + 225n/16 ≤ 347(4n+32k) + 72 · 313n/2000.

Now average over a fresh initial prediction. At E k ≤ 313n/2000,
E R ≤ (1−1/400000)n. The [exact recursive construction](THINNED_SQUARE.md#why-it-terminates)
therefore applies. The very small slack is a theoretical bound only.

[PilotSquare.lean](../../LinearMatroid/PilotSquare.lean) checks the local
charge identity in units of 1/144, the slice inequality, the variance
and victim arithmetic, policy mixture and final strict margin. The
couplings, probability induction, implementation of the filters and
assembly of the recursive tree are written arguments.

[Exact enumeration](../../scripts/check_pilot_square.py) checks the victim fixings,
per-rate charge identity, marked group monotonicity and variance bound
in 79,461 weighted cases on small uniform, loop/parallel and Vámos
instances. It tests fixed marked groups, without assuming a predictor.
