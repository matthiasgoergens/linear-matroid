# Change the sampling multiplier after the first forecast

[Union rank](UNION_RATES.md) controls squared forecast changes and lowers sufficient two-base retention to 70.1%.

**70.45% retention on two bases suffices for general expected
linear comparisons.** The [previous bound](POOL_FEEDBACK.md)
was 70.5%. This uses the same open hypothesis with a slightly
weaker numerical requirement. There is no additional stability
hypothesis.

Specifically, minimise in a strict order and charge only weight
comparisons. Suppose on every matroid supplied as two disjoint
bases of size r we can use expected O(r) comparisons to choose
r labels X and a matroid Q on X such that every loser of Q loses
globally on every run and

    E rank(Q) ≤ 0.2955 r

on each order. Then all matroids admit exact Las Vegas optimisation
in expected linear comparisons. It suffices to name I in the other
half of expected size at least 0.7045 r whose members all win on
restriction to X ∪ I. Contract I there to get Q.

The important change is that the second set of sampling rates
depends on what the first experiment predicts. If a label looks
unlikely to survive, we would like to spend less on sampling it.
But when we change the rates this label might become very likely
to survive. The rank inequality below actually gives us credit for
some of these reversals. We prepare two experiments and buy only one.

## 1. Compare the two experiments through their union

Under any common prior let p,r be product rate vectors. Write q,v
for the respective probabilities of surviving the sample filter.
A label survives if it raises rank over its cheaper sampled
predecessors, regardless of its own coin. Hence Σ p q is expected
sample rank, and likewise for r,v. Products below are coordinatewise.
Use the following signed quantity per label, with positive part ⁺.

    D = r(v−q)⁺ + p(q−v)⁺ − v(r−p)⁺ − q(p−r)⁺.

**Lemma.** Σ D ≤ 0, even if some rates rise and others fall.

Couple both samples by common uniforms per label. Their union has
rates w = max(p,r). Its survival probabilities u satisfy u ≤ q,v
by diminishing returns. Therefore

    Σ r(v−q)⁺ ≤ Σ r(v−u) ≤ Σ (w−r)u ≤ Σ (p−r)⁺ q.

The middle inequality uses monotonicity of expected rank. Exchange
the two experiments and add. Equivalently the local inequality is
D ≤ pq+rv−2wu. There is no need to solve the union.

For instance on a label where both quantities rise, D = pv−rq.
With p = t q and r = s v this is (t−s)qv. So if the second
multiplier is smaller, a rise in both quantities contributes
positively to a sum known to be nonpositive. Adding a positive
multiple of D to our lower bound is safe **after summation**.

## 2. Two matched experiments

Write clip(x) = min(1,x). First describe ideal rates with a common
posterior. Use

    t = 1.17863,   s = 1.0541,   J = [0.287,0.345],
    p = clip(t q),
    r = clip(m v),       m = s if q ∈ J, otherwise t.

Even though s < t, we never assume r ≤ p. Three useful bounds are

    q outside J                 D ≥ 0,
    q in J                      D ≥ −(t−s)q²,
    q in J and v ≥ 0.39         D ≥ (t−s) · 0.287 v.             (1)

For unchanged multipliers the rates are monotone with a
nonincreasing rate-to-survival ratio. For changed multipliers p is
uncapped. If v ≤ q, D = −(t−s)qv. If v ≥ q but r ≤ p, D = sv²−tq².
Otherwise D = pv−rq ≥ (t−s)qv. At v ≥ 0.39 we are in the last case.

## 3. Local gain and numerical proof

Use [nested dual certificates](POOL_FEEDBACK.md) on an n-label
rank-k input. The gain counts certified losers less total volume
of exact requests. Put d = 0.2955 and b = 1.8515. As in that proof,
in each experiment the child guarantee is b(d n−k)−L n on the
child's own size and rank. Use these parameters for the experiments.

| Probability | Multiplier | c | e | λ = c−e |
| ---: | --- | ---: | ---: | ---: |
| 3/5 | t | 2.37136 | 1.02784 | 1.34352 |
| 2/5 | m | 2.37160 | 0.98113 | 1.39047 |

To recall the accounting, in each case the sample gives a dual
pool whose losers win in the sample. With probability λ/b apply
the child certificate routine to that pool, contract those winners
and pay for the residual sample. Reassemble the exact sample answer
and use bounded insertions to certify global losers. Sample winners
only reduce the bill. The inherited loss is at most 0.76 L n.

In generic notation for either row, let x be survival probability
and P the sampling rate. Let Y be posterior survival given the mask
and f the survival probability given the order. Set ε = 10⁻⁹ and

    h = (c−e)d,    z = E[f 1{f ≥ 1−ε}],
    g = E min(cY,e(1−Y)+h) + 2cε.

The [overlap and chord bounds](POOL_FEEDBACK.md#4-a-price-for-overlap)
give 0 ≤ z ≤ x ≤ 1 and either

    g ≥ e(1−x)+h
    or  z ≤ 0.42  and  (1−z)(g−h) ≥ (cz−h)(1−x).              (2)

Indeed (e+h)/(c+e) < 0.42 in both rows. Up to replay, padding
and insertion errors, the lower bound on gain before the inherited
loss is Σ [1−z−P+P(g−cd)]. Add b(Px−d) locally, writing

    F = 1−z−P + b(Px−d) + P(g−cd).

Since Σ Px ≤ k, we recover b(d n−k) in addition to Σ F.
Use F₁ at (p,q) and F₂ at (r,v), with separate z,g in the two
rows. The key pointwise inequality for the ideal rates is

    0.6 F₁ + 0.4 (F₂ + 1.065 D) ≥ 0.00008.                   (3)

Here is a breakdown of the [Lean proof](../../LinearMatroid/TwoSlopes.lean).

* Always F₁ ≥ −0.0006. Outside J we have F₁ ≥ 0.00054 and
  F₂ ≥ −0.00056. Use the first line of (1).
* In J we have
  0.6 F₁ + 0.4 (0.01484 − 1.065(t−s)q²) ≥ 0.00008.
  This suffices whenever F₂ ≥ 0.01484 by the second line of (1).
* Otherwise in J we have v ≥ 0.39 and
  F₂ + 1.065(t−s) · 0.287 v ≥ 0.0012.
  The third line of (1) pays for the reversal.

For the quadratic estimates, the first branch of (2) permits
substitution of z=x and the lower bound on g. In the second branch
with P=Mx uncapped, let B be F with z=x and g=cx. For A=1+M(c−h)
and y=x−z the loss satisfies

    (1−z)(B−F) ≤ (Ax−1−y)y.

Completing the square suffices for most bounds. In the first row
for x ≤ 0.42 use the sharper B−F ≤ 3.97(x−a)² with a=0.30056.
For z ≤ a the square bound gives this directly. For z > a write
y=(x−a)−(z−a) and use A−2 ≥ 3.97(x−a). The formalisation checks
these bounds, both caps, (1), the rank comparison, (3) and the
depth calculation over rationals. The inequalities extend to real
probabilities by continuity on each branch, approximating g from
above and q from within its specified interval. The learning and
recursion arguments are written proofs.

## 4. Why the two forecasts can be prepared together

Work under an arbitrary prior. We need both forecasts at the
**same final history**. The procedure for
[stabilising a finite list of evaluations](MATCHED_RATES.md#2-choosing-the-rates-before-the-final-sample)
is enough. The discontinuous choice of J needs some care.

First, with multipliers Mᵢ fixed in advance in {s,t}, iterate the
opposite endpoints under the map min(1−a,a+Mᵢ qᵢ), for a small
constant a > 0. If the old lower and upper endpoints are x,y,
the new ones l,h, and the survival probabilities at x,y are u,v,
the ordinary squeeze reads

    a(y−x) ≤ Mᵢ(xu−yv) + 2[(l−x)+(y−h)].

**Divide by Mᵢ before summing.** The rank term then has nonpositive
sum and the weighted width Σ(y−x)/Mᵢ contracts by a factor at most
1−a/2. Thus a constant number of evaluations suffices. For changing
posteriors use the same backwards budgets as for one multiplier,
with Lipschitz factor at most t/a. The argument is uniform over
the frozen vector of multipliers.

Prepare p first. Record and stabilise an extra evaluation Q of its
survival probabilities. Freeze m using **Q** to test membership
in J. Prepare r at these multipliers. Finally perform decision
replay training for both capped pool experiments. For this last
step sum the two conditional variance potentials on their respective
fresh masks. If either movement guarantee fails, run the
[replay block](TILT_PAIR.md#2-replay-for-decisions-including-absolute-error)
for that experiment. It decreases its potential by a fixed positive
fraction of n while the other cannot increase in expectation.
Cap the combined training at fixed linear depth by Markov, leaving
half the error allowance for overflow. All earlier evaluation
budgets include these later steps. Everything is finite for fixed ε.

For actual rates p,r and final forecasts q,v we can thus make

    E Σ (|Q−q| + |p−clip(tQ)| + |r−clip(mv)|) ≤ εn

and both replay movement errors at most εn. Apply (3) at Q and v.
For the first row use z₀=min(z,Q) and g₀=g+c|Q−q|. These obey
(2) at Q since the chord is increasing in z and its absolute slope
in x is at most c. No estimate on how often Q and q straddle a
band boundary is needed. In (3) replace the scores and D by their
actual values. The expected loss is at most 30εn by the triangle
inequality. Indeed 0 ≤ g ≤ 2 here, each product in D changes by
at most the sum of the input errors, and clipping the first-row
z and adjusting g costs at most (1+c)|Q−q|. Now sum and use §1
at the actual common posterior. This order of operations matters.

## 5. Closing the recursion

The remaining padding, replay, chord and release losses are below
30εn by the estimates in [pool feedback](POOL_FEEDBACK.md#5-paying-for-the-certificate)
with the displayed constants. Choose one experiment with the listed
probabilities after training. Only its mask is drawn. For finite
minimax use the same bounded witness score as in
[the single-experiment proof](POOL_FEEDBACK.md#6-removing-the-prior-and-closing-both-recursions),
with that row's λ. The term D is only for analysis. The mixture
score uses neither posterior probabilities nor a child answer.
Round both rate vectors at the end on a sufficiently fine finite
grid, keeping the chosen multipliers and allowing [a/2,1−a/2]
for the insertion theorem. Coupling and minimax leave at least
0.00007 n slack on every order.

Start at depth zero with no reports or requests and deficit bd n.
At each depth ignore the positive slack when propagating the
deficit, multiplying it by at most 0.76. At depth 45 the inherited
deficit is below 0.00001 n. Hence the certificate routine has
expected gain at least b(d n−k)+0.00006 n, with expected linear
local comparison cost. Apply it to the hypothesis's Q and average
over Q. The rank charge cancels. As in the
[two-base reduction](../projections/PARTIAL_STEP.md), the half-size
r is at least a quarter of the parent size N, after reversing
and dualising to make all certified losers real decisions.
All paid exact calls plus the residual have conditional expected
total size at most (1−0.000015)N. Summing expected volumes gives
almost sure termination and expected O(N) comparisons.
