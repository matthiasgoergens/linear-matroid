# A comparison can invalidate a matched sampling plan

The [binary cube](RATE_CUBE.md) allowed wildly changing forecasts
under arbitrary sampling rates. Its controls always survived, so
matching the rates to the forecasts disabled the switches. Here the
switches work **at exact fixed points** of the [steep sampling
rule](STEEP_RATES.md#2-seven-safe-rates). Even allowing all mixtures
in that table and recomputing the forecasts cannot repair the old
plan with a small change.

For any T we give a binary matroid on n = 50 · 2^T labels partitioned
into two supplied bases, a prior and a sequence of T rounds.
At the current posterior choose a matched rate vector p. Learn
one bit by a single weight comparison. In every round, on **either**
outcome, all three statements hold.

* Survival forecasts at the old rates change by more than 0.0004n
  in total absolute distance.
* Keeping the new forecasts fixed, moving the rates into their
  allowed intervals costs more than 0.0008n in total absolute distance.
* Every matched vector for the new posterior, even with forecasts
  recomputed at its own rates, lies more than 0.00003n from p.

The starting point of each round is chosen by the construction.
This refutes stability for arbitrary choices of matched points.
It leaves open the [existential criterion](STEEP_RATES.md#5-what-remains-after-the-counterexample)
allowing preliminary comparisons and a judicious choice of point
and replay experiment. Indeed the changing bits here are easy to
learn in advance.

## The rule

For a hidden cheap-first order and independent sampling rates p,
let qₓ(p) be the posterior probability that x raises rank over its
cheaper sampled predecessors. The event ignores x's own coin.
Use ε = 10⁻⁸ and H = 1−ε. Call a rate allowed at q if it lies in
the convex hull of the following entries whose intervals contain q.

| Rate | Interval |
| ---: | :--- |
| .22 | [0, .436] |
| .45 | [.425, .470] |
| .55 | [.466, .493] |
| .625 | [.490, .518] |
| .70 | [.512, .550] |
| .80 | [.540, .610] |
| H | [.580, 1] |

A vector is matched if every pₓ is allowed at qₓ(p). This includes
the continuous interpolated rule capped at H. Our starting points
can obey that particular rule. The table lists sufficient bands
from the earlier proof, without claiming they are maximal.

## Build a switch with two settings

Use m = 2^T data coordinates indexed by subsets x of [T]. As in
[the original cube](RATE_CUBE.md#the-switch), the vectors vₐ with
entry 1 at x precisely when A ⊆ x are a binary basis. Contracting
the vectors with j absent from A pairs up the unit vectors eₓ on
each j-edge into independent parallel pairs.

For each vₐ introduce 23 private coordinates with unit vectors
b₁,…,b₂₃. Replace vₐ by 24 segments

    b₁, b₂, …, b₂₃, vₐ + b₁ + ⋯ + b₂₃.

Make two parallel copies of each segment, in banks A and B.
In the original coordinate space a selected set of segments
spans exactly the directions vₐ for which all 24 segments are
represented. Indeed cancellation of the private coordinates
forces all coefficients in a chain to agree, after adding the
coefficients of parallel copies.

For each x introduce a further private unit vector uₓ and two labels

    Eₓ = uₓ,             Dₓ = uₓ + eₓ.

Bank A together with E is a basis and bank B together with D is
another. Each bank spans the original space and all the segment
coordinates. The extra m columns give the remaining private
coordinates in the quotient. This accounts for all 50m labels.

## The prior and the comparisons

Choose a uniform hidden subset w of [T]. Within D use increasing
Hamming distance to w with fixed public tie breaks. All other
internal orders are public. Independently of w draw one block
order for the whole experiment.

* With probability .19 use A, E, D, B. Call this the active case.
* With probability .31 put A then B before both data blocks.
* With probability .50 put B then A before both data blocks.

In the last two cases put D before E with conditional probability
.36/.81, and E before D otherwise. Thus D precedes E with total
probability .36.

At round j compare D indexed by the empty set and by {j}.
This reads bit j of w in every block order, revealing nothing
about the block order or the other bits. All statements below
condition on any earlier results of these comparisons. The
product masks serve only to define the forecasts.

## Matching the controls

On each chain indexed by a subset missing j, give all A copies rate
H and their B partners .625. Reverse the rates on all other chains.
Give all E labels rate H.

Each segment's earlier copy always survives. Before the first bank
there are no other columns, and the whole bank is independent.
Either copy is first with probability 1/2. A low copy can survive
when second only if its partner was absent. Its forecast therefore
lies in [.5,.5+ε/2], prescribing .625. A high copy is second with
both banks ahead of D and E with probability at least .31. In that
case absence of its partner suffices, by independence of distinct
segments. Thus its forecast is at least

    .5 + .31(1−.625) = .61625,

prescribing H. Each E label survives whenever E comes first among
the two data blocks, giving at least .64 and prescribing H too.
These calculations hold for **all** data rates.

Complete the vector by a fixed point on D of the continuous capped
interpolation. Such a point exists by Brouwer on [.22,H]^m since
the forecasts are polynomials in the sampling probabilities.
The estimates below work for every allowed completion. There is
no need for a fixed point selection to depend on unobserved bits.

## Forecasts with and without missing segments

Keep the real D coins. For ideal forecasts make every earlier E
present. When both banks precede D, contract every control direction.
In the active case contract exactly the directions missing j.

In the ideal experiment D always survives when it precedes E, never
survives when E and both banks precede it, and competes just with
its partner in the active case. Write r for that partner's rate.
The preferred endpoint on every j-edge is the endpoint agreeing
with bit j of w. The ideal survival probabilities are therefore

    before the comparison            .55 − .095r,
    afterwards, preferred            .55,
    afterwards, disfavoured          .55 − .19r.

These formulas hold even after conditioning on any earlier bits.
In particular the preference is independent of the sample coins.

For either posterior, writing q and Q for real and ideal forecasts
at the same rates, we claim

    Σ over D of pₓ |qₓ−Qₓ| ≤ (25ε + .625²⁴/2)m < .000007m.     (1)

For a fixed sampled D and order, adding one column ahead of D
can only remove D winners, and removes at most one by the rank
difference formula. The reverse operation adds at most one.
The earlier controls affect D only through their span in the
original coordinates, by cancellation of private segment coordinates.
Thus each missing or extra complete direction costs at most one
changed winner. Pass through the common directions if both sorts
of error occur. The expected number of missing earlier E labels
is at most εm. Missing intended chains cost at most 24εm by a
union bound. Only the active case has unintended chains, at most
m/2 of them, each requiring all 24 low coins. This proves the
bound on expected changed D winners. Independence of the own
coin converts it to (1).

## The displacement

Call an estimate bad if its absolute error exceeds .001. Since
every rate is at least .22, (1) gives at most .000007m/.00022 bad
estimates in each posterior. Of the m/2 disfavoured endpoints keep
those with good estimates at **both** endpoints before the comparison
and at themselves afterwards. There are more than .4m left.

For any such pair both initial forecasts are at most
.55−.095·.22+.001 < .540. Both rates must therefore be at most
.70. Feeding this back, both forecasts are at least
.55−.095·.70−.001 = .4825, forcing both rates to be at least .55.
Afterwards the disfavoured endpoint's forecast is at most
.55−.19·.55+.001 = .4465. At these forecasts its largest allowed
rate is .45. Its forecast fell by at least .095·.55−.002 > .05.
Summing gives the first two claims.

Finally let p' be **any** matched point for the posterior after
the comparison. Let q' denote that posterior's forecast function.
At each retained endpoint either its rate drops by at least .10
or its new rate exceeds .45, requiring q'ₓ(p') ≥ .466 and hence
a forecast increase of at least .019 from q'ₓ(p). By the
[product Lipschitz inequality](MATCHED_RATES.md#1-the-sampling-theorem)
we have ‖q'(p')−q'(p)‖₁ ≤ ‖p'−p‖₁/.22. Counting endpoints gives

    .4m < (10 + 1/(.019 · .22)) ‖p'−p‖₁.

This proves the third claim. It allows changing the switch settings
as part of the repair.

[Lean](../../LinearMatroid/MatchedCube.lean) checks the band
implications, the noise allowance and all three distance calculations
over rationals. The earlier [cube formalisation](../../LinearMatroid/RateCube.lean)
checks the binary transform. The matroid construction, coupling
and fixed point argument are written proofs.

## What a positive argument must use

If we use arbitrary matched points, even one comparison can force
a large move. That says little about a solver free to choose its
points. In fact giving **all** A copies the high rate keeps the
same control setting through all rounds here. In the active case
this contracts nearly every original direction instead of exposing
one particular pairing. More simply, T preliminary comparisons
learn w and a constant number learn the block order. This is an
obstruction to a universal stability estimate, not a lower bound
on solving the matroid.
