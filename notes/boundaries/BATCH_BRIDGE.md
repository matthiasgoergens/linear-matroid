# Why the order of a batch matters for matching

[Correlated prices](PRICE_WINDOW.md) improve the full logarithm to
log(2+p/k) for p distinct patterns. Independent prices can pay the
full previous loss even with just two quotas.

Take an independent batch gaining d winners. Turn on just the new
winners, one switch at a time. Each displaces one old winner. The
result is a perfect [displacement matching](REPLAY_CUTS.md), and
every edge is a possible exchange. The order of these switches is
ours to choose in the proof. It need not be the hidden weight order.

For a cut A let R(A) be the range of its winner count over legal
orders. Write N(A) for the number of matched edges crossing it.
At one step the count goes up by one on a crossing from a switch
inside A, down by one on a crossing from outside, and stays fixed
otherwise. Thus N(A) is the total variation of this count.

* A **uniform permutation** really can cost Θ(√d) crossings on a
  cut of range one, even for two laminar quotas.
* An order with g monochromatic runs of switches costs at most
  g R(A) by monotonicity on each run. Thus a depth-first order
  achieves N(A) ≤ 3 R(A) simultaneously on any laminar family.
* For **k arbitrary prescribed cuts**, one random permutation law
  achieves E N(A) ≤ O(√(k log(2d))) R(A) on each. If we retain
  just a fixed fraction below one of the matching, the factor is
  O(√k), sharp in general. The retained matching is a consecutive
  segment of a single displacement path.

## A shared seat

Take two groups A,B, each with m switches and m+1 stationary labels,
m ≥ 1. Each group can supply m+1 winners, subject to a total quota
of 2m+1. Take no known comparisons. Every basis takes either m or
m+1 from A, and both counts occur. Thus R(A) = 1.

Put all stationary labels first in the order

    A₁ B₁ A₂ B₂ … Aₘ₊₁ Bₘ₊₁.

Each switch can move independently from behind the list to a private
place in front. Initially all switches lose. Every moved switch wins
and unmoved switches still lose. After a switches in A and b in B
have moved, the last candidates under the two group quotas are
A_{m+1−a} and B_{m+1−b}. The earlier one wins the final seat, so
the number from A is

    m + 1[a ≥ b].

Turn on A first and the count never changes. Turn on B first and
it changes twice. Alternate starting with B and it changes 2m times.

### The random order

A uniform permutation gives a uniform balanced word in the two switch
types. The walk a−b starts and ends at zero. Crossings of the cut
are exactly traversals of the edge between 0 and −1. Their number
is twice the number of departures from zero to −1. By reflection
its expectation is the expected number of all departures from zero.

Put Cᵢ = binom(2i,i). There are Cᵢ C_{m−i} balanced words visiting
zero after 2i steps. Summing visits, omitting the final one, gives

    E N(A) = 4^m / Cₘ − 1 ∼ √(πm).

Indeed the convolution of C with itself is 4^m by squaring the
generating function (1−4z)^(−1/2). This proves the square-root
loss in [replay](REPLAY_CUTS.md) is necessary for uniform switch
orders, since d = 2m and every victim has at most m same-side
switches. It leaves open how well we can do by choosing the order.

## One order for overlapping cuts

Here is a way to make [cut prices](CUT_PRICES.md) return one
actual matching. That proof used a different conditional switch
context for each mover. We integrate over thresholds of one price
vector, so every retained edge is realised along the same path.

Give the k cuts independent uniform prices zⱼ in [−1,1]. Give
switch x score

    uₓ = εₓ + Σⱼ sⱼₓ zⱼ,

with distinct fixed offsets in (0,1) and signs +1 inside each cut,
−1 outside. Turn switches on by decreasing score. Ties have
probability zero. Let N_T(A) count crossings whose switch has
score in [−T,T]. For **each** listed cut,

    E N_T(A) ≤ T R(A).                                        (1)

Fix all prices except the price z of A. At a fixed threshold t,
turn on exactly those switches with score above t. As z increases
from −1 to 1, inside switches turn on and outside switches turn off.
Hence the count in A is nondecreasing and its total jump is at most
R(A). Except at finitely many thresholds all changes are isolated,
almost surely in the other prices. Same-slope score lines coincide
with probability zero by the offsets, and opposite slopes meet once.

A jump of one at a switch is exactly a crossing when that switch
is reached in decreasing score order for that z. Integrate these
jumps over t in [−T,T]. Along each score line dt has absolute value
dz, and at the crossing all other active switches have higher score.
Thus the integral is exactly the integral of N_T(A) over z in
[−1,1]. Divide the upper bound 2T R(A) by two to obtain (1).

By Hoeffding, the expected number outside the window for T > 1 is
at most 2d exp(−(T−1)²/(2k)). Taking T = 1+√(2k ln(2d)) costs at
most one extra edge in expectation. A zero-range cut cannot have
a crossing, and positive ranges are at least one. This proves the
full bound. Alternatively T = k+1 always includes all switches.

For q omitted edges, 0 ≤ q < d, take

    T = 1 + √(2k ln(4d/(q+1))).

With probability at least half at most q switches lie outside.
Condition on that event and keep the first d−q switches in the
window. By (1) every cut pays at most 2T R(A) in expectation.
The centres and ends of the window depend on the prices, with no
dependence on which cut we later test.

### A local version

Switch x may designate just a subset of cuts, setting all its other
coefficients to zero. If each switch designates at most s cuts,
replace k by s in the tail bounds. For a given cut (1) then counts
only crossings from switches designating that cut. Indeed the other
score lines are horizontal and contribute no jumps. In particular
if each possible displacement is covered by total weight at least
one from its designated separating cuts, a half matching gives
d ≤ O(√s) Σ w_A R(A), recovering the support bound with an actual
matching. One can leave edges uncovered and add their maximum
matching size to the weighted bill for the retained edges.

### Sharpness at fixed coverage

Use the [binary affine example](../cuts/STOPPED_PRICES.md#why-the-square-root-cannot-disappear)
on n labels with no known comparisons. Put one basis first and the
complementary basis last. Advance all labels in the latter to private
front positions. We have d = n/2. There is a list of k = Θ(log n)
affine hyperplanes separating every pair on at least a quarter of
the list. For each hyperplane A, the range is exactly its connectivity
r(A)+r(E−A)−r(E) = Θ(n/√k), attained by putting either side first.
Every matching of a fixed positive fraction of d therefore costs
Ω(n) crossings on average over the list. Even a distribution over
arbitrary matchings must pay Ω(√k) times the range on some cut.
Whether one can drop the extra logarithm for full paths remains open
here.

[Lean](../../LinearMatroid/BatchBridge.lean) checks the quota comparison,
edge traversal test and exact central-binomial convolution by a
telescoping induction. The [checker](../../scripts/check_batch_bridge.py)
runs greedy on every switch count and checks 250,952 balanced words
for m from one through ten. The probability and price arguments
are written proofs.
