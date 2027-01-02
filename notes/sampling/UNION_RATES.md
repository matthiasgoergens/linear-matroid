# The union rank controls squared forecast changes

[Complementary pools](SEED_POOL.md) allow either direction after the comparisons, variable pool sizes and three separate score tests.

[Graph pools](GRAPH_POOLS.md) show why guaranteeing even 84% correct predictions can leave every half above this rank threshold.

**70.1% retention suffices.** Suppose on every matroid supplied as
two disjoint bases of size r we can choose r labels X and a matroid
Q on X in expected O(r) comparisons. Require that every greedy loser
in Q loses globally on every run, and E rank(Q) ≤ 0.299 r on each
strict order. Then arbitrary matroids admit exact optimisation in
expected linear comparisons on every order. Unweighted work is free.

For example it suffices to retain I from the other half with
E|I| ≥ 0.701 r, all of whom win on restriction to X ∪ I.
Contract I in that restriction. This hypothesis remains open.
The [previous sufficient fraction](TWO_SLOPES.md) was 70.45%.

## A stronger charge for changing the sampling plan

Use a common prior on cheap-first orders. Let q and v be survival
probabilities at product sampling rates p and r respectively.
A label survives when it raises rank over its cheaper sampled
predecessors, regardless of its own coin. Products, maxima and
minima below are per label. Then

    D = pq + rv − 2 max(p,r) min(q,v)       satisfies    Σ D ≤ 0.

Indeed couple by common uniforms and take the union. It has rates
max(p,r) and survival at most min(q,v). Its expected rank is at
least both Σ pq and Σ rv. This proves the claim by averaging.
We never buy the union. The previous charge used a further
inequality that could lose all the information about a change.

For example when p=tq and r=tv we have **D=t(q−v)²**. In particular
two exact uncapped matches with the same positive multipliers
(even varying by label) must agree. This also gives stability.
If the two rates differ from those formulas by absolute errors
α and β per label then Σ t(q−v)² ≤ 3 Σ(α+β), by the triangle
inequality. This statement needs a common posterior. It does not
assert stability through arbitrary learning.

## Uniqueness and stability through a posterior update

More generally, give each label a continuous nondecreasing rate rule
P on [0,1], with P(x)/x nonincreasing for x>0 and P(x) ≥ ax for
a common a>0. This covers P(x)=min(1,tx) with a=min(1,t).
For q ≤ v, substitute p=P(q), r=P(v). Then

    v D = q(pv−rq) + r(q−v)² ≥ av(q−v)².

For v=0 both forecasts vanish. Exchange the roles for q>v.
Consequently there is a **unique matched plan**. Existence follows
by Brouwer applied to rates mapped to P of their forecasts, which
are continuous since the latter are finite coin polynomials.
Uniqueness follows by summing the lower bound on D.

Suppose we use a matched plan p, take some observations and wonder
how far a fresh match might move. Let q be the old forecast, Q the
forecast **at p** under the new posterior, and v the forecast of
its new matched plan. Apply the rank argument under the new
posterior to p and the new plan. Replacing Q by q in the charge
changes it by at most 3|Q−q| per label. Thus

    a Σ(q−v)² ≤ 3 Σ|Q−q|.

This also works for changing the rule. At the same posterior,
if p is the old plan and R is the new rule, then

    a Σ(q−v)² ≤ 3 Σ|p−R(q)|,

using the lower bound for R after replacing p by R(q) in D.
Only the **new** rule needs the shape assumptions here. These
estimates do not control how much is learned at the old rates.
In particular the [steep switching example](MATCHED_CUBE.md)
uses a rule outside this class.

## How to spend the charge

Follow the [two-experiment reduction](TWO_SLOPES.md#3-local-gain-and-numerical-proof).
Here are all replacements for its scalar estimate. Set

    d = .299, b = 1.8543993, t = 1.2323074,
    w = .8084217, γ = .4948146.
    First row    c = 2.2896579, e = .9537562, probability 1−w.
    Second row   c = 2.5714021, e = 1.0084774, probability w.

For either row put h=(c−e)d. At survival x and rate P the score is

    F = 1−z−P+b(Px−d)+P(G−cd).

Here z counts near-certain survival mass, 0 ≤ z ≤ x, and G is the
expected two-line bound with its chord allowance. By
[pool feedback](POOL_FEEDBACK.md#4-a-price-for-overlap), either

    G ≥ e(1−x)+h    or    z ≤ .42 and (1−z)(G−h) ≥ (cz−h)(1−x).

Use p=min(1,tq). Given q choose m from

    .9219455, 1.07, 1.12, 1.17, t, 1.2567295.

With r=min(1,mv), the choice guarantees **for every v** and all
admissible row data

    (1−w) F₁ + w (F₂ + γ D) > .00012.                         (1)

The following finite rule specifies m without access to v.

## Verifying the continuum inequality

In a row put B₀=1−x−P+b(Px−d)−Pcd. In the first case use the
lower bound B₀+P(e(1−x)+h). In the second write u=(x−z)/(1−z).
Then G ≥ cx−(c−h)u and x−z=(1−x)u/(1−u) for x<1. Thus use

    B₀ + Pcx + inf_{0≤u<1} [A u/(1−u) − B u],
    A = 1−x,    B = P(c−h).

At x=1 this still works since the infimum is −B and G ≥ h.
The infimum is zero for A ≥ B, otherwise 2√(AB)−A−B by completing
the square. Take the smaller of the two bounds.

Use a common grid of multiples of 1/150 on [0,1] augmented by all
clipping points 1/m inside the interval. On each q interval choose
the multiplier maximising the minimum of the left side of (1)
using the bounds above, over both endpoints and all grid v.
Break ties by list order. At a shared endpoint either interval
works. [The exact checker](../../tools/check_union_rates.py) rounds
each square root down to a multiple of 10⁻⁹ by integer square root.
It gives a uniform grid lower bound above .00020.

To see why the grid suffices, round q and v to adjacent grid
endpoints preserving their means, with the **same uniform draw**
for rounding upward. Rate functions are affine on each interval.
The rounding preserves order and hence the mean of min(q,v).
The mean of max(p,r) can only increase. Both rounded extrema are
monotone in the common draw in the same direction, so the mean of
their product is at least the original product. This follows also
by multiplying their differences on two independent draws and
taking expectations. The negative cross term therefore helps.

Each row bound is an infimum of quadratics on its interval. With
u fixed, the coefficient of x² is at most m(b+c), using t in row
one. Rounding increases the expected value by at most this
coefficient bound times the variance, since one may take the
infimum after averaging. Each variance is at most 1/(4·150²).
Including the positive pq and rv terms the total coefficient bound
is at most 1.2567295(b+2.5714021+2wγ) < 7. Hence (1).

## Using the estimate on real experiments

As in [the preparation proof](TWO_SLOPES.md#4-why-the-two-forecasts-can-be-prepared-together),
freeze the interval choice at the recorded forecast Q before
preparing the second matched plan. The weighted squeeze works for
every displayed m, since 0 < m ≤ 3/2. Use ε=10⁻⁹. With final
forecasts q,v and actual rates p,r the expected sum of

    |Q−q| + |p−min(1,tQ)| + |r−min(1,mv)|

is at most εn. Train both pool experiments before buying one.
Apply (1) at Q,v, replacing first-row z by min(z,Q) and increasing
G by c|Q−q| as in the previous proof. Returning to actual data
costs at most 30εn in expectation. Indeed each rate or forecast
has Lipschitz constant at most three in D, the change in z and G
costs at most (1+c)|Q−q|, and 0 ≤ G ≤ 2. Now sum and discard
the nonpositive charge at the common final posterior.

The [same accounting and minimax](POOL_FEEDBACK.md#6-removing-the-prior-and-closing-both-recursions)
apply since 0 < λ=c−e < .85b and both chord cutoffs are below .42.
The padding, posterior replay, chord and bounded insertion errors
cost less than 30εn together, using c<3 and e<1.1. Round the final
rates finely enough to keep .00010 n slack after minimax. The
score used for minimax omits D. At depth 70 the inherited deficit
is at most .85^70 bd n < .00001 n. This leaves expected certificate
gain at least b(d n−k)+.00009 n on rank k. Apply to the hypothesis's
pool and average. The rank term is nonnegative in expectation.
The [outer reduction](../projections/PARTIAL_STEP.md) gives pool
size at least a quarter of the input size. Expected total child
volume contracts by a factor at most 1−.00009/4, proving the claim.

[Lean](../../LinearMatroid/UnionRates.lean) checks the local charge
comparison, square identity, chord substitution, square-root lower
bound, interpolation and covariance inequalities, squeeze and depth
arithmetic over rationals. The finite grid check is Python with
exact fractions. The reduction and assembly are written proofs.
