# Count the jumps of a hidden chain, not its levels

[First exits](LATTICE_COLOUR.md) give a height bound on arbitrary lattices for monotone binary terms.

A [single quota can hide every additive split](EXTREME_EXTENSION.md).
What if we can split the objective after introducing some auxiliary
prices, each with a great many possible values?

**Result.** For bounded-rank terms and a bounded number of hidden
chains, total rank R, we can halve the projected function with total
absolute marginal error O(m + √(mR)) on **every order at once**.
The chains can be arbitrarily long. The rounding works even with
O(m) additional hidden bits. With linear total visible incidence
we get an exact algorithm using O(√(mR)) extra comparisons and
O(√(mR) log(2+R/m)) ordinary solver volume for R ≥ m.

The point is that the visible answer takes only m steps. Charging
all possible hidden steps, as in a direct application of
[uniform halving](UNIFORM_HALF.md), can lose the whole saving.
Instead interpolate between two objectives and only charge the
jumps between consecutive visible prefixes.

## Model and bound

Use m ≥ 1 visible bits, b hidden bits and h finite hidden chains.
Write X for the visible subset and Z for the remaining coordinates.
On the full product take normalised monotone integer submodular
functions fᵢ of positive ranks rᵢ (values at the top). Put

    R = Σ rᵢ,    B = Σ rᵢ²,    r = max(1,maxᵢ rᵢ),
    d = m + b + mh.

Let s ≤ h bound the number of chain coordinates any one term uses.
The target is

    F(X) = min_Z [ c(Z) + Σ fᵢ(X,Z) ].

Here c is a sum of arbitrary integer unary functions, one per hidden
coordinate. One may constrain joint feasibility to any sublattice
projecting onto all X. Submodularity of the minimum follows by
trying meet and join of minimisers. Ignore additive constants.

There is a subcollection and a choice of rounded unary costs giving
an integer submodular g by the same formula with

    max_π ‖Δπ F − 2Δπ g‖₁ ≤ O(d + √(d B log(2+r(1+s)))).       (1)

We can choose the cheaper side of the partition by any fixed
nonnegative additive term budget. Unweighted enumeration suffices.
For example on each chain we may have one distinct threshold per
occurrence. A term may pay one if any of its visible keys or hidden
bits is present or any of its thresholds has been reached. These
are rank-one terms since the zero sets form an ideal closed under
join. A chain can then have Θ(R) relevant levels. Neither the
number of levels nor the magnitudes of unary prices occur in (1).

## Project along short paths

Write A for the full objective and C for twice the proposed rounded
objective. For a fixed visible order, minimise (1−t)A+tC on every
prefix as t goes from 0 to 1. Each minimum is continuous piecewise
affine. On each open piece choose the greatest minimiser at every
prefix, subdividing at all changes. These choices are nested.
Indeed meet and join of optima at nested prefixes are also optimal
at the respective prefixes, so the larger greatest optimum contains
the smaller one.

Let P₀,…,Pₘ be the resulting joint states. The derivative of each
projected increment on this piece is the change of C−A from Pⱼ₋₁
to Pⱼ. Integrating and using the triangle inequality bounds the
final error by

    max_P Σ_{j=1}^m |(C−A)(Pⱼ) − (C−A)(Pⱼ₋₁)|.                (2)

Take all nested joint paths with one new visible bit per step.
The hidden endpoints are unrestricted. In particular no refinement
to a complete flag of hidden states is necessary. Rounding each
unary cost down after division by two leaves residual values 0 or
−1. Each hidden bit changes once at most, each chain at most m
times, so these terms cost at most b+mh.

## How many different sums can the paths test?

For each path and m signs form the vector

    wᵢ = Σⱼ signⱼ (fᵢ(Pⱼ)−fᵢ(Pⱼ₋₁)) / rᵢ   in [−1,1].

On a list of l terms, allowing repetition, the number of different
restricted vectors is at most

    exp(O(d log(2 + l r (1+s)/d))).                              (3)

Here is the encoding. A chain step invisible to a term when all
other coordinates are at bottom is invisible everywhere, by
diminishing returns across coordinates. Thus on chain a, keep only
the thresholds where at least one listed term increases with the
other coordinates at bottom. Their numbers nₐ satisfy Σ nₐ ≤ lrs.
The path assigns each such threshold to its first stage from 0
through m, or m+1 for never. These assignments are weakly increasing
on each chain. Their number is

    ∏ₐ binom(nₐ+m+1,m+1) ≤ binom(lrs+h(m+1),h(m+1)).

Use one packet for all the hidden chain moves of a stage, including
initial and final moves. For each of the m+b bits and m+2 packets,
record a sign (zero outside the measured steps) and the total
increment of the listed terms on that move. Refine each stage into
its individual bit moves and its packet in any fixed order. Start at
bottom and end at top. This refinement is only for decoding terms,
which are defined on the full product even if a refined state is
infeasible. There are q = 2m+b+2 records, at most
3^q binom(lr+q,q) possibilities since the increments sum to at most
lr. These estimates give (3) by the binomial bound and q ≤ 4d.

**Why the records suffice.** Once the threshold stages are known,
view the packets as ordered, ignoring invisible levels. Two paths
with these records can still interleave bits differently. At any
prefix of the first refined path, take the corresponding set of
moves in the second path. It includes an initial segment of the
packets. For each term the sum credited to those moves in the
second path is at most the value on that prefix. Indeed omit the
other moves, all bits, so each retained increment can only grow.
The totals in the records give equality after summing over terms.
Every term must therefore attain equality at every prefix. Taking
differences recovers the individual move credits, and the recorded
signs recover w. This avoids paying for a permutation of the bits.

## Choose the terms

Keep each term independently with probability one half. Its
coefficient in C−A is a fair sign σᵢ. The term contribution to
(2) is bounded by the supremum of Σ σᵢ rᵢ wᵢ. For B > 0 put
mass rᵢ²/B on index i. As in the
[packing proof](UNIFORM_HALF.md#counting-distinguishable-restrictions),
M ≥ 2 vectors separated by ε in this weighted Euclidean norm are
distinguished by a list of O(log M / ε²) indices. Substitute in
(3) and absorb the logarithm of (log M)/d to obtain

    log M ≤ O(d log((2+r(1+s))/ε))       for 0 < ε ≤ 1.

Indeed y ≤ C log(K(1+y)) implies y = O(log(2K)) for absolute C.
At resolutions 2^(−j) take maximal separated nets, starting from
zero. The [signed-sum estimate](UNIFORM_HALF.md#sum-over-resolutions)
bounds the expected supremum by

    O(√(dB) Σ_{j≥0} 2^(−j) √(log(2+r(1+s)) + j)).

This proves (1). Complementing the sample negates its whole term
error before projection, preserving its bound in (2) separately
from the unary charge. Thus we can also halve an additive budget.

## Exact recovery for sparse visible incidence

For this part assume hidden feasibility is independent of X. Let
V be the sum over terms and visible bits of singleton increments
at bottom. Assume bounded r,h, b = O(m), V = O(R), R ≥ m.
The projected function is monotone with visible increments bounded
by these per-bit sums, by trying the previous minimiser. Use
[symmetric copies](COUNT_REPAIR.md#replace-the-constraints-by-symmetric-copies)
on at most V labels. The following costs are worst-input expectations.

At each level choose the half with smaller budget T = R+V.
Its new T is at most half. Stop at T ≤ m with an ordinary solve.
Otherwise solve the half recursively, double its counts and clip
to the available copies. By (1) this predicts the winning prefixes
with at most K = O(√(mT)) wrong labels, taking a known upper bound
K ≥ √(mT). The absolute constants in the rounding bound can also
be avoided by enumerating the actual worst error of the chosen
half. No density assumption on the child is needed.

Here are details of the ordinary volume to repair one level.
Put Dⱼ = 2^(2^j) and take the least a ≥ 0 with Dₐ ≥ T/K.
Use a levels of [square repair](SQUARE_REPAIR.md#four-corners),
inheriting the prediction on free labels. At depth i the total
errors are at most 2^i K pointwise. The expected total volume is
at most 4·2^i K D_{a−i}. Indeed with D = D_{a−i−1}, use sampling
rate 1/(2D). Each node of volume N and error k contributes at
most N/D + 4Dk expected child volume. Since the previous scale is
D², the claimed induction follows. At depth a pay for ordinary
solves, of expected total volume O(K log(2+T/K)).

There are O(log²(2+T/m)) nodes. Each needs at most
O(m log(2+T/m)) expected comparisons outside ordinary calls by
[batched maxima](../../THEORY.md#verification-and-sampling).
Thus the local comparison bill is O(√(mT)), using
log³(2+x) = O(√x) for x ≥ 1. Sum the geometric budgets, including
the terminal solve, to get

    O(√(mR)) extra comparisons,
    O(√(mR) log(2+R/m)) ordinary solver volume.

This gives any fixed power saving below one half in the
[repeated-key target](../boundaries/KEY_WINDOW.md) conditional on
a linear ordinary solver and R comparable with input volume. The
repair minors need no chain presentation. The construction gives
no such presentation for arbitrary grouped ranks.

[Lean](../../LinearMatroid/ChainProjection.lean) checks the affine
identity in integer units, zero summed deficits, complement symmetry
and the repair step. The path counting, interpolation over the reals
and probabilistic proof are written arguments.
