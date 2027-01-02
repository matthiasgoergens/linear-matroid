# Match the sampling rate to the probability of surviving

[Bounded insertions](DEEP_VICTIMS.md) improve the sufficient retention threshold to 71.1% by allowing a small extra recursive budget.

[Variable pools](OUTWARD_CUTS.md) separate the prediction and certification requirements and allow cutoffs chosen in hindsight.

**A sufficient condition for linear expected comparisons.** On every
matroid presented as two disjoint bases of size r, choose a set Y of
r labels and name I ⊆ Y in expected O(r) comparisons. Write X for
the other r labels. Require on every strict order that

* every member of I wins on restricting to X ∪ I, on every run,
* E|I| ≥ **0.727 r**.

This reduces the [two-rate requirement](JOINT_TILT.md) from 73.5%
to 72.7%. As there, it also suffices to supply **any** matroid Q on
X of expected rank at most 0.273 r whose losers are all global
losers. No Q answer is needed. We do not know how to construct such
a Q in general. The result also applies to the
[local rank loss criterion](../adaptive-tests/DEFECT_ROUTES.md).

The method uses many different sampling rates in one call. Each
label's inclusion probability is about 1.1 times its own probability
of surviving the resulting filter, capped at one. These probabilities
depend on each other and on a posterior that changes as we learn.
The key is a rank identity controlling the gap between two iterations
started at opposite extremes.

## 1. The sampling theorem

Minimise on n labels with rank k, counting only comparisons. Suppose
on every restriction we can predict its greedy mask with expected
correct fraction at least 0.727 − ε in expected O(n) comparisons
on every order, for every fixed ε > 0. Ignore empty restrictions.

We can buy **one** exact restriction answer on a sample S and certify
global losers Z with expected O(n) additional comparisons such that

    E[|Z| − |S|] ≥ 1.87 (0.273 n − k) + n/4000.              (1)

Only correct certificates are returned, even on unfavourable draws.
The constants in the comparison cost can be very large. We assume
free structural computation. First work under an arbitrary known
prior on strict orders. Section 6 removes the prior.

For rates p in [a,1−a]^n with a a sufficiently small positive fixed
constant, draw independent sample coins. Write K_i(S) for the bit
that i raises rank over its cheaper sampled predecessors, and F(S)
for the sampled optimum. Thus F_i(S) = 1{i in S} K_i(S). The test
K_i ignores its own coin. Let q_i(p) be its mean over the prior
and coins. Two facts hold for every prior:

    x ≤ y implies q(x) ≥ q(y),
    p · q(p) = E rank(S), nondecreasing in p.                 (2)

The first is diminishing returns under coupled coins. For the second
sum the sampled winner probabilities. Also

    ‖q(x) − q(y)‖₁ ≤ ‖x−y‖₁/a.                               (3)

For ordered rates use x · (q(x)−q(y)) ≤ (y−x) · q(y).
For arbitrary rates pass through their coordinatewise minimum.

## 2. Choosing the rates before the final sample

We will obtain a comparison history H and rates p chosen from H.
Hereafter q means the posterior function given H, evaluated at p
unless otherwise indicated. For arbitrarily small fixed ζ > 0 we
can ensure both

    E ‖p − min(1,1.1 q)‖₁ ≤ ζn,                              (4)
    E Σ_i p_i E_S |Pr[K_i(S)=1 | H,S] − 1/2|
        ≥ 0.227 E Σ_i p_i − ζn.                              (5)

The inner expectation is over a fresh sample drawn at p given H.
In (5) the conditional probability ignores the coin at i, so the
left side is the Bayes advantage **on the included labels**.

### First hold the posterior fixed

Put T(x) = min(1−a,a + 1.1 q(x)) coordinatewise. Start at
x = a and y = 1−a on every label. Replace them simultaneously by

    l = T(y),        h = T(x).

Antitonicity gives x ≤ l ≤ h ≤ y throughout by induction. For a
single coordinate with u = q_i(x), v = q_i(y), we have

    a(y−x) ≤ 1.1(xu−yv) + 2[(l−x)+(y−h)].                    (6)

Indeed when l is uncapped, 1.1(xu−yv) ≥ x(h−a)−y(l−a).
When l is capped, l=y and xu−yv ≥ −(y−x). Sum (6).
The first term has nonpositive sum by (2), so each iteration
contracts total width by a factor at most 1−a/2. Within a constant
number J of iterations the lower endpoint has arbitrarily small
total residual ‖T(x)−x‖₁, uniformly in n and the prior. This argument
does not require the ordinary Lipschitz constant of T to be below one.

### Now allow learning during iteration

A small precaution matters. Learning how to predict at a chosen
rate vector changes the posterior, which might invalidate the vector.
We stabilise the finitely many evaluations used in the iteration.

For any fixed history, rates z and budget Bn for later comparisons,
we can first spend O_{B,τ}(n) comparisons so that any continuation
within that budget changes the posterior q(z) by at most τn in
expected ℓ₁ distance from its value just after this preparation.
Indeed q(z) is the posterior mean of a fixed vector in [0,1]^n,
whose entries average over hypothetical coins at z. As long as a
continuation violates the bound, run it. Its expected sum of squared
movements exceeds τ²n by Cauchy–Schwarz. These movements telescope
against total conditional variance, initially at most n/4. Here a
continuation is a whole policy over the random histories from these
runs, with its cost averaged from the initial history. Optimising the
policies is uncharged. One may restrict to a deterministic depth cap
for future work, as below.

Implement the J iterations with this preparation before recording
each of their 2J evaluations. Choose budgets backwards, large enough
at each evaluation to cover all later work on every branch. This is
finite: for depth budget Bn the variance loop can itself be capped
at ceil(1/τ²) rounds of that depth, and J is fixed. After the last
iteration, freeze the resulting lower vector p. Perform the
[decision replay preparation](TILT_PAIR.md#2-replay-for-decisions-including-absolute-error)
at these fixed rates to get (5). Specifically, truncate the assumed
predictor at a constant times n comparisons with arbitrarily small
loss by Markov, then use the replay lemma for the unequal product
law. It gives posterior decisions before drawing the final sample
that lose arbitrarily little expected accuracy relative to seeing
the sample and then running the predictor. This last preparation
can also have a fixed linear depth cap, by Markov and returning
arbitrary predictions on overflow. Apply it conditionally at each
history where p was frozen.

Compare the recorded iteration with the ideal one run under the
**final** posterior H. At each recorded argument the expected
discrepancy in q from later learning is at most τn by construction.
If the expected sum of the two endpoint errors is e, at the next
iteration it is at most 2.2τn + (1.1/a)e by (3). Starting with
zero and taking τ small enough for the fixed J makes the final
error arbitrarily small relative to n. Another application of (3)
controls the residual. The difference between the clipped map and
min(1,1.1q) is at most a per coordinate. Choosing first a, then J,
then τ proves (4). All rates and evaluation choices ignore the
actual fresh sample.

## 3. How much can the sample reveal?

Condition on H. Fix the order π temporarily. For each i let

    f_i = E_S K_i(S) given π,
    w_j = p_j/(2−p_j),
    h_i(S) = Σ w_j over absent j whose insertion kills K_i(S).

In particular h_i is zero if i already fails. For any decreasing
Boolean function of independent coins, with h defined this way,

    Var f ≤ E √h.                                              (7)

Here f in (7) denotes the Boolean function, not its mean. To see
this, split on a coin of rate t, with zero and one slice means
A ≥ B and d = A−B. In the zero slice the extra summand in h is
t/(2−t) times the indicator that this coin kills the function.
By the Euclidean triangle inequality and induction, the zero slice
mean of √h is at least

    √(v(A)² + t/(2−t) d²) ≥ v(A) + t d²,      v(A)=A(1−A).

For the last step, 2t v(A)+t²d² ≤ t/(2−t), by d ≤ A and
(1−(2−t)A)² ≥ 0. The one slice gives v(B). Mix the two inequalities
to get the variance identity. This sharpens the coefficient in
[one-sided resampling](GROUP_VICTIMS.md) for individual coins.

Return to the posterior. Set L_i = E_π f_i(1−f_i),
W_i = Pr[h_i>0], U_i = E h_i. By (7) and Cauchy–Schwarz,

    L_i ≤ √(W_i U_i),       Σ_i p_i U_i ≤ Σ_j w_j (1−p_j) q_j.  (8)

For the second inequality h_i ignores coin i. Thus the left counts
the weighted killings of sampled winners. Each absent j can kill
at most one sampled winner, and only if it survives. This proves
(8) without assuming independence of different victims.

There is a direct rational proof of the first inequality in (8).
For one fixed order, track the triple (mean, expected boundary
weight, probability of nonempty boundary) on each slice. Suppose
the zero slice has triple (A,u,v) before adding the pivot coin.
Let z be the probability of the union of its old boundary and the
event that this coin kills the bit. Then z ≥ v and z ≥ d. With
w = t/(2−t), the same coefficient inequality gives

    (v(A) + t d²)² ≤ v(A)² + w d² ≤ vu + w d² ≤ z(u+w d).

Here v(A) denotes the variance function and plain v the old
boundary probability. Mix this estimate with the one-slice bound.
The relation x² ≤ UV for U,V ≥ 0 is preserved under averaging,
since it is equivalent to 2cx ≤ U+c²V for all rational c on
rational inputs. The mixed left quantity before squaring is exactly
the variance of the parent. Finally mix over orders. This proof
needs only two lower bounds on the union probability.

Use [all one-bit changes](FILTER_CHANGES.md) to identify every
victim counted by W = Σ W_i, sampled or absent. The expected cost
is O(n/a) after the sample solve. Indeed the table algorithm costs
O(n plus the number of changes), and for each toggled coin the
expected number of changes is at most 1/a by the same own-coin
argument. Every victim is a certified loser since even one additional
predecessor suffices to span it. These losers are disjoint from
the ordinary rejections. Our conditional expected surplus is

    n − Σ_i (p_i+q_i) + W.                                    (9)

## 4. The price of seeing the sample mask

Let Y_i = Pr[K_i(S)=1 | H,S], d_i = |q_i−1/2| and t_i = 1/2+d_i.
Then

    E_S |Y_i−1/2| ≤ d_i + L_i/t_i.                            (10)

For q_i ≥ 1/2 the excess on the left over d_i is E(1−2Y_i)₊,
at most E(q_i−Y_i)₊/q_i. By convexity the numerator is at most
E(f_i−K_i(S))₊ = L_i. Indeed H fixed, π and the fresh coins are
independent. For q_i ≤ 1/2 complement the bit.

Write p⁰_i = min(1,1.1q_i) and Δ = ‖p−p⁰‖₁. We have
p⁰_i ≤ 2.2 t_i². Consequently (8) gives

    Σ_i p_i L_i/t_i
       ≤ 2Δ + √(2.2 W Σ_i p_i U_i)
       ≤ 2Δ + √(2.2 W A),       A = Σ_i q_i p_i(1−p_i)/(2−p_i).

For the first inequality use min(p_i,p⁰_i) in the Cauchy–Schwarz
step and charge the excess separately. Combining with (5),(10)
and 0.8√(2.2 W A) ≤ W + 0.352 A yields

    E W ≥ E Σ_i 0.8 p_i(0.227−d_i) − 0.352 E A − 2.4ζn.      (11)

This is how the same test covers two cases. If knowing the sample
does little, the rates directly exploit the bias of q. If knowing
the sample helps, the extra victims pay for that advantage.

## 5. Numerical margin

For 0 ≤ q ≤ 1, d = |q−1/2|, p = min(1,1.1q),

    1−q−p + 1.87 pq + 0.8 p(0.227−d) − 0.352 qp(1−p)/(2−p)
       ≥ 1.87 · 0.273 + 0.0005.                              (12)

[Lean](../../LinearMatroid/MatchedRates.lean) verifies this pointwise
with exact rational coefficients. One can multiply by 2−p and
check two cubics and a line. On the cubic pieces expand about
0.4123 and 0.6276 respectively and bound the cubic remainder
by a quadratic using the interval endpoint.

The left side is 5-Lipschitz in p on [0,1], so using the actual
rates costs at most 5Δ after summing. Sum (12), use Σ p_i q_i ≤ k
and substitute (11) into (9). For ζ ≤ 1/100000 the surplus exceeds
the right side of (1) by a fixed positive multiple of n.

## 6. From a prior to every input

Cap the pre-solve preparation at fixed linear depth as above.
Each deterministic comparison tree ends at a **rate vector**.
Score it on a fixed order by the expected rejection and victim
count less sample size, averaging over fresh product coins at
that leaf. No exact solve was used in preparation. Keep the coins
outside the minimax game. If we instead made the realised subset
the leaf action, the resulting mixture need not retain the cost
bound for the table of changes.

Round rates to a finite rational grid in [a/2,1−a/2]. Coupling
the coins changes the expected score by at most 2n times the sum
of absolute rounding errors, so mesh o(1/n) with sufficiently
small prefactor preserves the strict slack for every n. We now
have a finite game. Every prior admits a mixture meeting the
bound, hence by finite minimax one mixture meets (1) on every
order. The game has rational payoffs and can be solved with free
unweighted computation. Conditional on each chosen tree, input
and reached leaf, the sample is still product and the expected
table cost is O(n/a).

For the claimed two-base application take Q = (M/I)|X in the
retention version. Local losers lift since global winners survive
restriction to X ∪ I and contracting its known winners preserves
the other decisions. The rank is at most r−|I|. More generally
use any Q as stated. Predict Y on the two-base input. The number
of missed winners is at most rank(Q), so expected bit accuracy is
at least 0.727. [Shared padding](../structure/SHARED_PADDING.md)
transfers this to every restriction with arbitrarily small additive
loss. Apply (1) conditionally on Q and average its affine bound.
This certifies at least r/4000 more losers than paid sample labels
in expectation.

As in [joint editing](JOINT_TILT.md), use the reversed dual of the
[two-base reduction](../projections/PARTIAL_STEP.md) to make those
losers lift to actual decisions. Its r is at least a quarter of
the original size. Recurse on the one paid sample and on the
residual after fixing the certificates. The total expected size
contracts by a factor at most 1−1/16000. Sampling the recursion
using mathematical answers first gives summable expected work,
almost sure termination and exactness by induction on finite trees.

## Scope of verification

Lean checks the coordinate squeeze (6), the coefficient in (7),
the scalar inequalities in (10) and the rate ratio, and (12).
It also checks the direct induction for (8) on abstract slice
summaries (theorem `victimBound`), the quadratic payment in (11),
and the final addition of the expected inequalities with both
error budgets (theorem `surplus`). The connection from actual
filter events to those summaries, posterior stabilisation, filtering
implementation and full recursive theorem remain written proofs.

An independent [small-instance check](../../experiments/matched_rates.py)
enumerates all masks for 70 uniform and binary examples with unequal
rates and three-order priors. It checks the squeeze and the disclosure
and victim bounds numerically. It does not simulate the learning policy.
