# Correlating prices to keep every switch in the matching

Fix an independent batch gaining d > 0 labels. Advance those switches
one at a time and match each to the old winner it displaces, as in
[batch matching](BATCH_BRIDGE.md). Write Nⱼ for the number of matching
edges crossing cut j and Rⱼ for the range of its winner count over
legal orders.

**Theorem.** For k prescribed cuts let p be the number of distinct
membership patterns among the switches. There is a distribution on
complete switch orders such that simultaneously

    E Nⱼ ≤ O(√(k log(2+p/k))) Rⱼ.                              (1)

For p = O(k) this removes the logarithm entirely, even with arbitrarily
many copies of each pattern. The previous full bound used log(2d).
We still do not know whether O(√k) works for every pattern family.
The [binary example](BATCH_BRIDGE.md#sharpness-at-fixed-coverage)
shows one cannot do better in general.

**Sparse version.** Each switch x may designate some cuts. Let aₓ
be its row of signs (+ inside, − outside), setting undesignated
entries to zero. Suppose each row uses at most s ≥ 1 coordinates,
and at most p **distinct rows** use any given coordinate. Count
only crossings from switches designating j. Then (1) holds with
s in place of k. In both statements opposite rows can count as one.

## A smooth price distribution

Let z have a density ρ on the k prices. Suppose for every row a
on our list we have |a·z| ≤ T almost surely. Put

    Bⱼ = ∫ sup_u ρ(z₁,…,zⱼ₋₁,u,zⱼ₊₁,…,zₖ) dz_{−j}.

Order switches by decreasing aₓ·z plus distinct offsets in (0,1).
Fix the other prices and threshold
the scores at a level t. The winner count in cut j is nondecreasing
as zⱼ increases. Its total jump is at most Rⱼ, giving

    E Nⱼ ≤ (2T+1) Bⱼ Rⱼ.                                       (2)

Each jump corresponds to a crossing when that switch is reached
in score order. Integrate over t in [−T,T+1], bounding the density
by its line supremum. On each nonhorizontal line |dt| = |dzⱼ|.
Horizontal lines can be ignored. Coincident jumps have measure zero
by the offsets. This is the [threshold argument](BATCH_BRIDGE.md#one-order-for-overlapping-cuts)
with a nonuniform density.

Start with the standard Gaussian density. Set

    L = √(2 ln(4+4p/s)),   T = (L+1)√s,
    h(u) = (max(0, 1 − max(0, |u|−L)²))².

Multiply the density by h(a·z/√s) for every distinct nonzero row
up to sign, then normalise. The product is positive near zero.
It is even and log-concave, with a flat part in each taper before
the last unit of its support. This enforces the bound T.

### Removing one factor

Under the law with just the factor for a deleted, the chance that
|a·z|/√s > L is at most η = 2 exp(−L²/2). To see this, rotate
the first axis to a. Its marginal is the standard Gaussian density
times an even log-concave function, up to normalisation. The latter
is nonincreasing in absolute value, so reweighting can only decrease
the two-sided tail. The rescaling factor ‖a‖/√s is at most one.

For completeness, the marginal assertion follows by integrating
out one variable at a time from the product of the remaining tapers
and the transverse Gaussian. Given two slices f,g of positive
integrals F,G, take the quantiles x(u),y(u) of their normalised
densities for 0 < u < 1. At the midpoint of the two slice parameters
the function at (x+y)/2 is at least √(f(x)g(y)). The change of
variable has derivative (F/f(x)+G/g(y))/2 ≥ √(FG/(f(x)g(y))).
Integration gives at least √(FG). The slices are continuous with
interval support and the argument applies on the positive interiors.
Zero integrals are immediate. Midpoint log-concavity gives
log-concavity by continuity, which here follows by Gaussian domination.

### The cost of a line supremum

For the normalised density put Iⱼ = E[(∂ⱼ log ρ)²]. By integrating
the absolute derivative along each line up to the maximum and back,
then applying Cauchy–Schwarz,

    2 Bⱼ = ∫ |∂ⱼρ| ≤ √Iⱼ.

Integration by parts gives Iⱼ = E[−∂ⱼ² log ρ]. Indeed the difference
integrates to the integral of ∂ⱼ²ρ, which is zero. The first
derivative is continuous and vanishes at finite support endpoints
and infinity. All formulas hold piecewise in the positive interior.
The Gaussian contributes one. On a taper shoulder at distance
v = |u|−L in (0,1),

    h(u) (−log h)''(u) = 4(1+v²) ≤ 8.

Hence the expected curvature of each taper before the chain rule is
at most 8η/(1−η) ≤ 16η. Use the deleted-factor law for the numerator
and note that restoring the factor preserves mass at least 1−η.
The chain rule costs 1/s for each incident row. Consequently

    Iⱼ ≤ 1 + 16pη/s ≤ 9.

Together with (2) this proves both claims. These are existence
arguments for permutations of a hypothetical batch. They use no
comparisons of hidden weights and give no efficient sampler guarantee.

## What prevents a smaller window?

Here is a limitation of (2) itself. For dimensions k = m l with
positive integers m,l, there are lists of p ≤ C m 2^l sign rows
for which every density supported on |a·z| ≤ T for all rows has

    T max_j Bⱼ ≥ Ω(√(k l)).

Thus even optimising the joint density cannot improve the order of
the estimate (1) from this window and line-supremum argument in
these regimes. This is independent of whether a better matching
exists. For the full sign cube, the simple reason is that the
window imposes Σ |zⱼ| ≤ T.

For the general construction take C m sign vectors vᵢ in m dimensions
such that the mean of |vᵢ·u| is at least c‖u‖₂ for all u. Existence
is shown below. Split the coordinates into l blocks of size m.
Take rows formed from the same vᵢ in every block with independently
chosen block signs, using every sign choice. Maximising over the
block signs, then averaging over i, gives

    T ≥ c Σ_blocks ‖z_block‖₂ ≥ c ‖z‖₁/√m.

Some coordinate therefore has E|zⱼ| ≤ T√m/(ck). Its marginal
density is bounded by Bⱼ. At least half the mass lies within twice
its mean absolute value of zero, giving 8 Bⱼ E|zⱼ| ≥ 1. This proves
the claimed obstruction. The rows can be realised as switch patterns
just by choosing the cuts on the switches.

For the sign-vector assertion draw independent uniform sign rows.
For a fixed unit vector u, X = v·u has E X² = 1 and E X⁴ ≤ 3 by
expansion. Thus Pr[|X| ≥ 1/2] ≥ 3/16 by Cauchy–Schwarz on the
part contributing at least 3/4 of the second moment. Also
E exp(|X|) ≤ 2 exp(1/2) by the product of coshes. By a binomial
lower tail and exponential Markov, the empirical mean of |X| lies
in [1/24,4] except with probability exponentially small in C m.
Union bound over a 1/512-net on the unit sphere of size at most
1025^m (pack disjoint balls of radius 1/1024). Take C large enough.
The empirical mean is a seminorm, so its maximum on the sphere is
at most 4/(1−1/512). Approximating any unit vector by the net now
gives a positive constant lower bound.

## Independent uniform prices can actually pay the logarithm

Use the [two-quota example](BATCH_BRIDGE.md#a-shared-seat) with
m = 2^(k−1) switches per group. The first cut is group A. Give
each group all sign patterns on the remaining k−1 cuts, once each.
Use independent uniform prices in [−1,1], with zero offsets since
all rows are distinct. Then

    E N₁ = (k+1)/2,    R₁ = 1.

Indeed, condition on the other prices. Their signed sums in
decreasing order are r₁,…,rₘ. If z₁ is positive the A list always
leads or ties, and no crossing occurs. If z₁ = −u is negative,
the B list leads, and the count changes twice per excursion away
from equal counts. The first excursion is compulsory. After i pairs,
i < m, there is a return exactly when rᵢ−u > rᵢ₊₁+u. Ties have
probability zero. Every gap is at most two since a path flipping
one sign at a time connects the extreme scores by steps of size at
most two. Integrating over uniform u in [0,1] gives conditional mean

    2 + Σ gaps = 2 + 2 Σ_{j>1} |zⱼ|.

Average over both signs of z₁ and then over the remaining prices.
This gives the formula and attains the order √(k log d) for that
price law. An order grouping A before B avoids all crossings of
this particular cut. This is no lower bound on the best order.

[Lean](../../LinearMatroid/PriceWindow.lean) checks the gap arithmetic,
telescoping, taper curvature bound after cancellation, and the
normalisation and precision inequalities. The calculus, probabilistic
estimates and matching theorem are written proofs. The
[exact checker](../../scripts/check_price_window.py) merges shifted lists
and integrates the first price for rational examples up to eight cuts.
