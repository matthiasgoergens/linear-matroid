# Independent rounding after lattice minimisation

[Flat-price rigidity](../lower-bounds/FLAT_RIGIDITY.md) rules out a universal small variation budget for lifts preserving every price in the usual flat formula.

The [three-valued example](LATTICE_COLOUR.md#why-the-binary-assumption-matters)
defeats every signing if we demand accuracy along every chain.
**Independent signs still work after minimisation on each fixed
visible order.** We can allow arbitrary finite lattices, arbitrary
term ranks and even perturbations that are not submodular individually.

The proof couples two walks. One ends in independent fair coins. The
other preserves the exact answer to the particular query. Only the
first walk is used by the algorithm. The coupling can depend on the
unknown order because it never changes the law of those coins.

## The theorem

Let a finite lattice L of height H project onto the Boolean lattice
of visible subsets by a map π preserving meet and join. Consider

    A_x(P) = A₀(P) + Σᵢ xᵢ fᵢ(P),         −1 ≤ xᵢ ≤ 1,
    F_x(X) = min { A_x(P) : π(P) = X }.

Require A_x submodular for all corners of the box, hence throughout.
No monotonicity is required. Let rᵢ bound the absolute variation
of fᵢ on every increasing chain, and put B = Σ rᵢ².
For independent uniform signs σ and each fixed visible order,

    𝔼 ‖ΔF_σ − ΔF₀‖₁ ≤ (2+2√2) √(k B),                         (1)

where k = H+1 always works. Below we give a potentially much smaller
rank parameter. There is no union bound over orders or lattice
states. In particular the expectation is outside the norm but
**inside** the worst case over visible orders.

For [halving](HALF_COUNTS.md), take A₀ = 2C + Σ fᵢ for integer
submodular C and integer submodular terms. Use the integer helper
obtained by minimising C plus the terms with positive signs.
Its doubled answer is ΔF_σ. For monotone terms rᵢ is their range.
Doubled terms can be put in 2C. More generally it suffices for all
corner objectives to have even integer differences between states.
Subtract the corner constant before taking halves.

Thus at total rank O(v), bounded term ranks and H = o(v), this
gives the required vanishing error on v labels. It also works at
unbounded height if k = o(v). This is a sufficient condition on a
presentation. We do not have it for arbitrary grouped ranks.

## A geometric lemma

Let K be any polytope in the sign box containing zero. At every
point y in K, restrict the tight constraint rows to coordinates
with |yᵢ| < 1. Suppose their span has dimension at most k. Then
independent fair σ admit a coupling to a random Y in K with

    𝔼 Σ rᵢ |σᵢ−Yᵢ| ≤ (2+2√2) √(k B).                         (2)

Use positive rᵢ, taking a limit in the expected minimum distance
for zero weights. Alternatively remove constant directions in (1).
The following finite proof uses only orthogonal projection and
second moments.

Start x = y = 0. A coordinate is active while both values are
interior. Freeze both values once either reaches a box wall.
On the active coordinates let Q be orthogonal projection onto
the span of the tight rows at y restricted to those coordinates.
The trace of Q is at most k. Put W = Σ_active rᵢ². Choose an
active i with

    ‖Q eᵢ‖² = Qᵢᵢ ≤ k rᵢ² / W,

which exists by summation. Move x along eᵢ and y along (I−Q)eᵢ,
using the same scalar step. All tight rows remain tight. The
feasible step interval is [−b,a] with a,b positive and finite,
since xᵢ is interior, inactive coordinates are fixed, and there
are finitely many inequalities. Take +a with probability b/(a+b),
otherwise −b. Each step freezes a coordinate or makes a previously
slack inequality tight forever. Thus the number of steps is bounded
by the number of coordinates plus the number of inequalities.

When no active coordinates remain, round each unfinished xᵢ to a
sign with conditional mean xᵢ, independently given the history.
The result is exactly independent fair signs. Indeed any product
of distinct x coordinates is a martingale since only one changes
per step and it changes with mean zero. Equivalently every corner
probability Πᵢ (1+σᵢ xᵢ)/2 for a prescribed σ has unchanged mean.
Final rounding does not increase expected absolute distance to y.
If xᵢ is unfinished then yᵢ is a sign, so distance to it is affine
on the whole interval. Take Y to be the final y.

### The bill

Group steps by the pre-step mass M/2 < W ≤ M for
M = B, B/2, B/4, … . Active sets only shrink. At entry to a
nonempty stage, condition on its history. The expected sum of
rᵢ² times squared scalar steps in the stage is at most M.
Indeed each update increases the conditional mean of Σ rᵢ² xᵢ²
by exactly that expected charge, and the initially active coordinates
have at most M available. Coordinates outside that set do not move.

The discrepancy x−y changes by the scalar step times Q eᵢ.
Displacements at different steps are orthogonal in expectation
by conditional mean zero, including when we stop at the stage
boundary. The stage's total displacement therefore has expected
squared Euclidean norm at most (2k/M) M = 2k. It is supported on
the stage's initial active coordinates. Cauchy–Schwarz bounds its
expected weighted absolute norm by √(2kM). Sum by the triangle
inequality. The geometric constant is √2/(1−1/√2) = 2+2√2.
This proves (2).

## Why the tight rows have low rank

Fix the order. Put c = ΔF₀ and let l(X) = F₀(∅) + Σ_{i in X} cᵢ.
The projected minimum is submodular by uncrossing, so l ≤ F₀
with equality at each prefix. Indeed add the members of any X
in the given order, using diminishing returns against the full
prefix. Choose a minimiser for each prefix at zero.

Take K to consist of all y in the box with

    A_y(P) ≥ l(π(P))   for every P,

requiring equality at the chosen prefix minimisers. Thus 0 belongs
to K, and ΔF_y = c for every y in K. The algorithm never constructs
K. In particular K can depend on the correct answer.

At a fixed y the tight states form a sublattice T. This follows
because A_y − l ∘ π is submodular and nonnegative. On any two
tight states the submodularity slack vanishes. It is affine in y
and nonnegative throughout the box. Its slope in every interior
coordinate must vanish, since one can move either way in the box
(even when doing so would leave K). Consequently the row

    u(P) = ( fᵢ(P) : |yᵢ| < 1 )

is a **modular vector function on T**. The equality constraints
only add duplicates or negatives of these rows. Box rows vanish
on restriction.

Take a maximal chain in T. Its rows span all rows. Induct up the
chain, starting at the bottom. At consecutive a < b, for any
P ≤ b in T not below a, the join P ∨ a equals b by maximality.
Thus u(P) = u(b) + u(P ∧ a) − u(a), covered by induction.
The span has dimension at most H+1. In (1) we may use the maximum
of its actual dimension over y in K. Only tight states under
answer-preserving changes enter this parameter.

## Transfer to the visible answer

Couple σ to Y by (2). For any two box points x,y,

    ‖ΔF_x − ΔF_y‖₁ ≤ Σ rᵢ |xᵢ−yᵢ|.

Interpolate linearly between them. Every prefix value is a finite
minimum of affine functions. On each open piece take the greatest
minimiser at each prefix. They form a chain by uncrossing and the
projection property. The derivative of the vector of increments is
the vector of differences of Σ (xᵢ−yᵢ)fᵢ along that chain. Its norm
is at most the right side. Integrate over the segment, as in
[short projected paths](CHAIN_PROJECTION.md#project-along-short-paths).
Apply this to σ,Y and use ΔF_Y = c. This proves (1).

## An exact comparison consequence

In the [exact recovery argument](CHAIN_PROJECTION.md#exact-recovery-for-sparse-visible-incidence)
replace the product of long chains by an **arbitrary hidden lattice
of height O(m)**. Use a product with the m visible bits, independent
hidden feasibility (a sublattice), bounded-rank monotone integer
terms, total rank R ≥ m and total visible singleton incidence
V = O(R). Here take zero fixed cost. No bound on the number of
states is needed.

At each recursive halving choose whichever side of the independent
partition has smaller budget T = R+V. Its expected error is at most
twice (1), by bounding by the sum for the two complementary signs.
Hence the bound K = O(√(mT)) in that argument holds in expectation.
The repair depth is chosen from this public bound. Expected errors
at depth i are still at most 2^i K, by conditioning on the actual
initial error. Recursive answers are exact and fresh coins are used.
The same proof gives O(√(mR)) extra comparisons and
O(√(mR) log(2+R/m)) ordinary solver volume. Long chains are still
better handled by the earlier result when height is large.

The rank-two diamond poses no contradiction. It chooses an arbitrary
bad chain *after* seeing the signs. Here the order is fixed first,
and the minimising chain can react to the signs. The coupling pays
only for that reaction. A single signing good on every order would
be a stronger claim.

[Lean](../../LinearMatroid/TightWalk.lean) checks the zero slope
step, chain span induction step, centred update and second moment
identities, and dyadic stage arithmetic. The polytope, probabilistic
and lattice arguments are written proofs.
