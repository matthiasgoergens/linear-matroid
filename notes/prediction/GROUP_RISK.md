# How much easier is estimating group counts than individual bits?

[Three overlapping solves](../repair/POLAR_REPAIR.md) raise the sufficient loss coefficient to any fixed value below 0.11554.

Assign each label independently and uniformly to one of g bins.
The assignment is public before any comparisons. Estimate the
number of minimum-basis winners in each bin. Charge the **sum** of
the squared errors plus λ times the number of comparisons, λ > 0.
Allow real estimates. Average over assignments and private coins on each
fixed order, then minimise the worst-order expected charge. Write
A_g(M) for this value. Write A(M) for the corresponding value when
estimating every individual membership bit. All ties are public.

Three facts answer the question in the worst case.

1. **Exact direct sum.** On any direct sum the A_g values add,
   even with only two bins, arbitrary interleaving of orders and
   a single set of g totals to output.
2. **Finite comparison.** For any b-label matroid,

       A(M) − b[1−(1−1/g)^(b−1)]/4 ≤ A_g(M) ≤ A(M).

   The error term is at most b(b−1)/(4g).
3. For any class closed under direct sums and **any** g(N) tending
   to infinity, the supremum over nonempty members of A(M)/|M|
   equals the limsup of A_{g(N)}(M)/N as N = |M| tends to infinity.
   In particular, infinitely slow growth suffices. This also holds
   for uniformly balanced bins (sizes differing by at most one).

These are equalities of minimax costs for each price, with no change
of comparison constant. The lower bounds allow adaptive comparisons
chosen with full knowledge of the bins. They do not assume the
forecasts arise from an estimated basis.

## Why independent estimators can be added

Without care their biases on a fixed input could accumulate
quadratically. For each summand project the estimate vector onto
the hyperplane with sum equal to the local rank. This subtracts the
mean error and can only improve squared loss. Before running a
local algorithm, randomly permute its bin names, then undo the
permutation on its output. For each fixed order the expected error
vector is invariant under all permutations, since the bin law is
uniform. It sums to zero, hence is zero. Use independent coins on
each summand. The errors from different summands are independent
on this fixed order and all cross terms vanish in expectation.
The local comparisons work without knowing the global interleaving.

For the reverse inequality, take independent least-favourable order
priors on the summands in public successive ranges. Minimax applies
because paths can be pruned to finitely many tree shapes and estimates
clipped to compact intervals. Equivalently round estimates to a finite
mesh, apply finite minimax and pass to the limit. The prior is over
orders alone and is independent of the bin assignment.

Fix bins and coins. At each leaf the posterior factors by summand,
since each comparison constrains just one order or has a public
answer. The best squared loss is the sum of conditional variances
of the bin totals. Independence makes it exactly the sum over
summands of the local conditional losses. The sum of the optimal
local continuation values is a lower bound throughout the tree.
At a stop use the variance identity. At a comparison only one
local continuation value changes, and it is at most the price
plus the mean of its two possible child values. Induct up the
tree and average over bins. This proves additivity. The lower
argument needs only the prescribed marginal bin law within each
summand. Independence of bin assignments across summands was
used only for the upper bound.

## The cost of collisions

For the upper bound on a single M, ignore bins during individual
prediction and centre forecasts to the correct rank. Let e be
the resulting error vector. Summing estimates in each bin gives
expected squared loss, conditional on e,

    Σᵢ eᵢ² + (1/g) Σ_{i≠j} eᵢ eⱼ = (1−1/g) Σᵢ eᵢ².

Any common pair collision probability works in place of 1/g.
This also handles uniformly balanced bins.

Conversely take a least-favourable prior for individual prediction.
At every leaf a singleton bin contributes exactly the corresponding
bit variance. Each label sharing a bin can lose at most 1/4 of
individual variance. All bin variances are nonnegative. Running
the same comparisons and predicting individual posterior means
therefore increases the charge by at most a quarter of the number
of labels sharing bins. The chance for a particular label is
1−(1−1/g)^(b−1). This proves the finite bound.

For the limit fix M first and take m copies with N = mb. The lower
bound on A_{g(N)} for the sum divided by N is at least

    A(M)/b − (b−1)/(4g(N)).

For balanced bins apply the direct-sum lower argument with the
individual hard prior in each copy. Now count collisions only
within each copy. The pair collision probability is at most 1/g
by sampling without replacement from the balanced sizes. This
gives the same displayed bound. Take m to infinity before taking
the supremum over M. The reverse bound follows from centring.

## A numerical target for arbitrary matroids

It suffices to estimate these counts with expected O(N) comparisons
and expected **total squared error at most 0.1155 N** on each order
for all sufficiently large N. Either bin law works. For g much
smaller than N this allows root mean square error of order √(N/g)
per bin. Even just beating the stated constant is enough.

Indeed if general linearity fails, the [hard posterior bound](GROUP_ROWS.md#the-posterior-on-a-hard-block)
gives, for parameters d just below D = (5−√13)/8 and η small,
a prior on a block of size b such that after any experiment of mean
cost C, the sum of expected posterior bit variances is at least

    b [(1/2−l)d + l/2] − 2a C,       l = d/(2+η),

with a arbitrarily small. The bracket tends to 0.115538… .
Use the theorem with λ = 2a small enough that the comparison charge
per label of the proposed algorithm fits strictly inside the gap.
This contradicts the lower bound. Conversely an exact solver gives
zero loss. As a baseline, estimating each bit by rank divided by N
and summing in each bin gives at most N/4 loss without comparisons.

For two bins the finite bound can lose nearly b/4. Moreover even
the exact direct-sum theorem simply reproduces the one-block
two-bin problem. It explains why using more independent copies
cannot by itself remove this loss. [Ordinary parity](CUT_PARITY.md)
already captures exact two-bin counts. Whether those suffice for
linear optimisation is open here.

[Lean](../../LinearMatroid/GroupRisk.lean) checks the additive
continuation bound for arbitrarily interleaved trees, the scalar
gain identity, the centred collision algebra and the variance
allowance in one bin. Independence, minimax, symmetry and the
asymptotic conclusions are written proofs.
