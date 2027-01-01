# How fast should the accuracy increase?

[Higher-order corrections](../repair/LOG_SCHEDULE.md) settle the sharp next coefficient and any fixed number of subsequent logarithmic terms.

There are two different answers for [radius repair](../repair/RADIUS_REPAIR.md).
For a fixed stopping depth, start with **small** samples and double
the sampling rate each round. For an infinite sequence giving a linear
bound, start with **large** samples and make them progressively smaller.
We can locate the leading constant for both calculations.

All logs are binary except ln. Use the comparison model with free
structural computation. At accuracy t ≥ 2 suppose a public graph on
the original n labels has at most n · 2^f(t) edges. Orders agreeing on
these edges must give greedy bases differing in at most n/t bits.
A constant factor on the error can be absorbed by rescaling t.

* If f(t) = O(t), and an exact solver on every m-label minor costs
  expected O(mL) comparisons with L ≥ 2, we obtain expected

      O(n √log L · 2^√(8 log L))

  comparisons on every input. This includes [sparse matching and
  linkage networks](ROUTE_TOLL.md). With H = 1 + log* n we may
  substitute 2H for L in the display since the [general solver](../general/FLOOD.md)
  has L = O(H log²(2H)), changing the exponent by at most O(1).
* For **any matroid**, expected linear comparisons suffice when,
  writing y = log t, for all sufficiently large t

      f(t) = O(1 + t · 2^(−√(32y) + √y/(ln y)²)).

  This includes the critical coefficient √32 with some room to spare.
  The previous sufficient coefficient was 7.

The limits below concern only a particular accounting method. Even
the [switch examples](BUTTERFLY.md) that force linear growth of f
can have linear comparison algorithms.

## The budget

Write s_d = 2^(−x_d) for the allowed expected live volume divided by n,
with x_0 = 0. Use p = 2^(−a) and t = 2^y at depth d. By lifting orders,
learning the induced graph and [repairing by four corners](../repair/SQUARE_REPAIR.md),
a sufficient budget for the next level is

    s_{d+1} ≥ 2p s_d + 2 · 4^d / (pt).                         (1)

Indeed there are at most 4^d calls, each with at most n/t prediction
errors even on adaptive minors. The expected child volume of a call
of size m with k errors is at most 2pm + 2k/p. By concavity and padding
to 4^d calls, the expected comparison charge at depth d is at most

    O(n s_d (1 + x_d + 2d + f(t))).

Here s_d ≤ 1 and the entropy term uses m log(en/m), increasing on
[0,n]. For Δ = x_{d+1} − x_d ≥ 0 take

    a = Δ + 2,      y = x_d + 2Δ + 2d + 4.                     (2)

Each term in (1) then consumes half the allowance. Round t upward
if necessary. The exponents need only constant additive precision,
rounding a up first and increasing y to compensate.

## A finite horizon

Take D = ⌈√(2 log L)⌉. Use Δ = D−d for d = 0,...,D−1. This keeps
y − x_d = 2D+4 **constant**, equalising the main charges. At depth
D we have x_D = D(D+1)/2 ≥ log L, so the terminal solver costs
expected O(n). At earlier depths x_d ≥ d and the entropy terms sum
to O(n). The prediction bill is O(nD · 2^(2D)), as claimed.

For the [adaptive batch criterion](ROUTE_TOLL.md#an-adaptive-version-for-arbitrary-matroids)
with F(t) = O(t), the extra density factor costs at most O(D²)
on top of the display. For graphs it is additive.

### Optimality within this budget

Give the accountant any positive volumes with s_0 = 1 satisfying
(1), any depth D and any rates. Charge exactly

    K = Σ_{d<D} s_d t_d + L s_D

per original label, ignoring all other expenses. Even allowing each
term of (1) the entire next budget, multiplication gives

    y_d − x_d ≥ 2(x_{d+1} − x_d) + 2d + 2.

So the sum of log charges is at least 2x_D + D(D+1). Include the
terminal charge twice and apply arithmetic-geometric mean to obtain

    2K ≥ (D+2) · 2^((D(D+1) + 2 log L)/(D+2)).

Put R = √(2 log L), u = D+2. The exponent is at least
2R − 3 + (u−R)²/u. For u ≥ R/2 the prefactor suffices, and for
u < R/2 the last term is at least R/2. Thus K = Ω(R · 2^(2R)).
This matches the upper bound up to constants. It explains why
retuning rates alone cannot make this sparse-network proof linear.

## An unbounded horizon

Use x_d = u(d)²/2 with u(d) = d + d/(2 ln d) for d ≥ 3, filling
in the first three values monotonically from zero. The small extra
term in u matters. Taylor expansion with bounded second derivative
of x gives

    2Δ = 2u(d)u'(d) + O(1)
       = 2d + 2d/ln d − d/(2 ln² d) − d/(2 ln³ d) + O(1).

Thus (2) gives y − x_d ≤ 4u(d) − d/(2 ln² d) + O(1), while
√(32y) ≥ 4u(d). Also √y/(ln y)² is asymptotic to
d/(4√2 ln² d). Hence s_d f(t_d) is at most

    O(2^(−x_d) + 2^(−Ω(d/ln² d))).

This is summable even after multiplying by any fixed polynomial in d.
The same argument works with F in place of f for adaptive batches.
Stop when x_D ≥ log L and use the exact general solver, so all
recursion is finite. For a purely rational schedule one can approximate
x_d to within one before rounding it to an integer, preserving the
estimates up to bounded additive errors in the exponents.

### Why √32?

Consider an infinite schedule with x_d ≥ 0 satisfying (1), charging
s_d t_d · 2^(−c√y_d) at every depth, c ≥ 0. Even **bounded individual
charges** require c ≥ √32. Indeed y_d − x_d ≤ c√y_d + O(1) implies
√y_d ≤ √x_d + O(1), by solving the quadratic. The necessary inequality
above gives x_{d+1} ≤ x_d + O(1+√x_d), so x_d = O(d²) by induction.
Let A = limsup x_d/d². Summing the inequality gives

    2x_D + D(D+1) ≤ c Σ_{d<D} √x_d + O(D).

Divide by D² and take a subsequence attaining A. The right side has
limsup at most c√A/2 by the eventual bound x_d ≤ (A+ε)d² for each
ε > 0. Thus 2A+1 ≤ c√A/2, forcing A > 0 and c ≥ √32.

[Lean](../../LinearMatroid/RadiusSchedule.lean) checks the finite schedule,
cutoff identity and telescoping necessary inequality for nonnegative
integer exponents (clipping negative log charges to zero). The real
inequalities, asymptotics and expectation argument are written proofs.
