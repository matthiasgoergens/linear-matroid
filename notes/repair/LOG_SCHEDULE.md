# A sharp hierarchy of corrections to the square repair schedule

[Five calls spend three cuts](DIAGONAL_REPAIR.md) lowers the sufficient interaction exponent from √32 to 4√log₂ 3 by averaging the same future cut across all descendants.

The [radius schedule](../adaptive-tests/RADIUS_SCHEDULE.md) located
the leading constant √32. We can settle the next term, including
equality, and any fixed number of further logarithmic terms. This
gives an [interaction theorem](INTERACTION_RATE.md) within a subpower
of the necessary rate on arbitrary matroids.

## The threshold

Let n be the original size. At accuracy t = 2^y assume that on every
m-label minor we can predict a mask with at most n/t expected wrong
bits on each order, at expected comparison cost O(A m f(t)), A ≥ 1.
Allow an exact terminal solver costing O(L m) on every minor. Sorting
suffices. All thresholds below are asymptotic, and bounded accuracies
can have any fixed finite cost factor.

Write u = √(2y), let l₁(u) = ln u, lᵢ₊₁(u) = ln lᵢ(u), and put

    Pᵢ(u) = l₁(u) ··· lᵢ(u),     Qⱼ(u) = Σ_{i=1}^j 1/Pᵢ(u)².

For fixed j ≥ 1 the following rate suffices for exact optimisation
in expected O(A n) comparisons:

    log₂ f(2^y) = y − 4u + (u/2) Qⱼ(u).                       (1)

This even allows a fixed polynomial factor in y for large y. For
j = 1 the positive correction is asymptotic to
2√2 · √y/(ln y)², improving the previous sufficient coefficient 1.
With the displayed logarithm convention the coefficient of the last
term is **sharp**. Replacing Qⱼ by Qⱼ + η/Pⱼ² for any fixed η > 0
precludes even bounded individual charges over an infinite schedule
in the budget below. This lower bound concerns the accounting only.

## The budget

Use [square repair](SQUARE_REPAIR.md) recursively with a fresh
predictor in every call. Bound expected total size at depth d by
n s_d, with s_d = 2^(−x_d), x₀ = 0. There are at most 4^d calls,
so at rate p_d a sufficient budget is

    s_{d+1} ≥ 2 p_d s_d + 2 · 4^d / (p_d t_d).                (2)

Each depth costs O(A n s_d (1+f(t_d))), including filtering. The
same schedule handles the graph and adaptive tests of the
[radius proof](../adaptive-tests/RADIUS_SCHEDULE.md#the-budget)
since their extra factors are polynomial in d along this schedule.
Use Δ = x_{d+1}−x_d ≥ 0 and take

    p_d = 2^(−Δ−2),     y_d = log₂ t_d = x_d + 2Δ + 2d + 4.

This gives each term half the budget. Rounding x upward to an integer
first only changes exponents by O(1).

## A cancellation at every order

Use a dot for the derivative with respect to ln d. Define

    Sᵢ(d) = Σ_{k=1}^i 1/Pₖ(d),      Wᵢ(d) = Sᵢ(d)/2.

The derivative of 1/Pᵢ is −Sᵢ/Pᵢ, so expanding the square yields

    Ẇᵢ + Wᵢ² = −Qᵢ/4.                                        (3)

Take w = W_{j+1}(d), U = d(1+w), x_d = U²/2. Start far enough
out for all logarithms to be positive, filling the finite initial
segment monotonically from zero. The second derivative of x in d
is bounded since w and its first two dotted derivatives are bounded.
Taylor expansion gives

    y_d − x_d − 4U = 2d(w² + ẇ + wẇ) + O(1)
                    = −d Q_{j+1}(d)/2 + O(d/ln³ d).

Now √(2y_d) = U + O(1). Replacing d by this argument in d Qⱼ(d)
costs O(d/ln³ d) since U−d = O(d/ln d) and the derivative is
O(1/ln² d). Thus log₂(s_d f(t_d)) is

    −d/(2 P_{j+1}(d)²) + O(d/ln³ d).

For fixed j, P_{j+1}(d) = (ln d)^(1+o(1)), so the charges are
summable even after any polynomial factor in d. Stop at the first
depth with x_d ≥ log₂ L and solve the remaining minors exactly.
The terminal charge is O(n). No infinite recursion is needed.

## Why a larger last coefficient cannot fit

Consider any infinite budget (2) with x_d ≥ 0, t_d ≥ 1 and bounded
s_d f(t_d), charging the enlarged formula with
Q = Qⱼ + η/Pⱼ². Take f positive and bounded below on the initial
range. Write U = √(2x_d), V = √(2x_{d+1}). Multiplying the two
necessary bounds on the terms of (2) gives

    V²−U² + 2d + 2 ≤ y_d−x_d ≤ 4U − U Q(U)/2 + O(1).          (4)

For the second inequality use bounded charges first to see that
√(2y_d) ≤ U + O(1). The correction 4u−u Q(u)/2 is eventually
increasing with bounded derivative. Extend it boundedly at small u.

In particular U = O(d) by bounded upward increments. Also U ≥ d/4
eventually. Otherwise at a sufficiently late such index the square
decreases by at least d/2 and stays below the same growing threshold
until forced negative. Write w_d = U/d−1. Dropping (V−U)² in (4)
and dividing by 2U(d+1) gives

    w_{d+1}−w_d ≤ −[w_d²/(1+w_d) + Q(U)/4]/(d+1) + O(d⁻²).

We detail the preliminary bound w_d = O(1/ln d). Since 1+w_d is
bounded above and below, the right side is at most −c w_d²/d + C/d²
for constants c,C > 0. Thus b_d = w_d + 2C/d is eventually decreasing,
bounded below, and has limit zero by the divergent harmonic sum.
In particular b_d ≥ 0. On indices from ceil(√d) through d, either
some b_i ≤ 4C/i, giving b_d ≤ 4C/√d, or w_i ≥ b_i/2 throughout.
In the latter case 1/b_i increases by at least c/(4i) each step,
again giving the claimed bound.

Consequently the drift inequality becomes

    w_{d+1}−w_d ≤ −[w_d² + Q(d)/4]/d + O(1/(d ln³ d)).

Put z_d = Pⱼ(d)(w_d−Wⱼ(d)). Subtract the Taylor increment of Wⱼ
using (3), then multiply by the next Pⱼ. The linear term cancels
because Ṗⱼ/Pⱼ = 2Wⱼ. Explicitly for a = w_d−Wⱼ(d),

    a_next ≤ a − (a² + 2Wⱼ a + η/(4Pⱼ²))/d + O(1/(d ln³ d)),
    Pⱼ(d+1)/Pⱼ(d) = 1 + 2Wⱼ/d + O(d⁻²).

Since Pⱼ² = o(ln³ d), eventually

    z_{d+1} ≤ z_d − (z_d² + η/8)/(d Pⱼ(d)).

The sum of 1/(d Pⱼ(d)) diverges by integration, so z becomes
negative. Thereafter its magnitude r grows by at least r²/(d Pⱼ).
Since r/(d Pⱼ) tends to zero, 1/r decreases by at least
1/(2d Pⱼ) per step. This is impossible.

[Lean](../../LinearMatroid/LogSchedule.lean) checks the dyadic step,
the polynomial identities for (3) and the excess, the normalised
drift, the cancellation and the reciprocal decrease over rationals.
The analytic estimates, summability and application to comparison
trees are written proofs.
