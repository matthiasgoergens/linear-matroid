# How weak must interactions be for linear comparisons?

[Five calls spend three cuts](DIAGONAL_REPAIR.md) lowers the sufficient interaction exponent from √32 to 4√log₂ 3 by averaging the same future cut across all descendants.

For a matroid M on n labels define K(b) by partitioning the labels
into blocks of size at most b. Minimise, over such partitions, the
maximum connectivity r(X)+r(E−X)−r(E) of a union X of blocks.
Use different partitions at different b if desired. Only the
original matroid needs to satisfy the bounds.

**Theorem.** For any fixed ε > 0, exact minimum basis optimisation
takes expected O(n) comparisons on every order if

    K(b) ≤ C n / (1 + log* b)^(1+ε)           for all 2 ≤ b ≤ n.

In fact, writing H = 1 + log* b, a weaker sufficient denominator is

    H · 2^√(32 log₂ H).

This replaces the [double logarithm](REPAIR_FRONTIER.md#a-slower-decay-of-interaction-suffices)
by an iterated logarithm. The algorithm is Las Vegas. It can find
the partitions by free structural search. For example the same
theorem holds with K(b) replaced by the number of arbitrary deletions
and contractions needed to leave components of size at most b.
Use these components and the removed singletons as blocks. Each
block-union cut ends at connectivity zero, and each operation changes
connectivity by at most one.

## A converse up to a subpower of the comparison rate

Let R(b) be one plus the largest optimal worst-order expected
comparison cost per label over matroids of size **at most** b.
For any nondecreasing g ≥ 1 consider the class

    K(b) ≤ n / g(b)                           for all 1 ≤ b ≤ n.

If this class admits a uniform linear bound then R(b) = O(g(b)).
Conversely it suffices that g(b) ≥ Ω(R(b)^(1+ε)) for any fixed
ε > 0. More precisely, write v(r) = √(2 log₂ r) and for large r put

    D(r) = r · 2^[4v(r) − v(r)/(2 ln² v(r))].

Extend D monotonically by a positive constant at small r. The largest
optimal comparison rate through n on this class is at most

    O(1 + max_{1≤b≤n} D(R(b))/g(b)).                           (1)

Thus if R is unbounded, the critical **power of R** is exactly one.
The endpoint g = R remains undecided by these bounds. If R is bounded,
all classes already have linear algorithms. The converse works with
an arbitrary fixed minor-closed class closed under adjoining loops,
using its own R throughout.

**Padding proof.** Take a worst instance through b, on m ≤ b labels.
Pad it with loops to N = ceil(m g(m)) labels. For s < m its interaction
is at most m ≤ N/g(s). For s ≥ m use the original instance as one
block and singleton loops. Optimising the padded instance still costs
at least the original comparison bill, by supplying the loops in
public order after all other labels. This proves the necessity. It
also works with the component removal metric above.

## From local solves to an accuracy schedule

R can be evaluated by finite unweighted search, using minimax over
comparison trees without repeated comparisons. Consecutive values
have bounded ratio. Indeed find the global minimum, contract it if
a nonloop and delete it otherwise, and solve the remaining problem.
This adds at most one to the rate. A nondecreasing known upper bound
with bounded jumps works just as well for the upper theorem.

Write A for one plus the maximum in (1). We want a predictor on
any current m-label minor at a chosen rate r ≥ 1. Use the first b
with R(b) ≥ A r. If none exists through n, solve exactly in expected
O(m A r) comparisons. Otherwise R(b) ≤ 2 A r. Project a minimising
partition at b onto the current minor. Every block-union connectivity
remains at most K(b) by [minor monotonicity](SCALE_REPAIR.md#the-algorithm).
The [local cut predictor](../cuts/LOCAL_CUT.md) solves one minor
per block, yielding at most 2 K(b) wrong bits at expected cost
O(m A r). By choice of A,

    2 K(b) ≤ 2 n A / D(R(b)) ≤ O(n / D(r)).

Here D(r)/r is eventually increasing. All hidden constants are uniform.
Only this absolute error bound on every minor is needed. Thus the
same argument works with other predictors, including
[approximate quota trees](../structure/CAPPED_MERGE.md#exact-optimisation-from-a-sequence-of-approximate-trees).

For sufficiently large y set t = 2^y, u = √(2y) and

    r = 2^[y − 4u + u/(2 ln² u)].

Then D(r) = Θ(t), since v(r) = u + O(1) and the exponent correction
has bounded derivative in u. Increasing r by a constant factor gives
at most n/t wrong bits. For bounded y a sufficiently large constant
rate suffices. Apply the [sharp schedule](LOG_SCHEDULE.md) with one
logarithmic correction at equality. This gives O(n A) comparisons.
The predictor and its partitions need no access to the hidden order
beyond the stated comparisons.

To obtain the explicit result use the [general upper bound](../general/FUTURE_TREES.md)
R(b) = O(H log₂(2H)). Substitution gives

    D(R(b)) = O(H · 2^√(32 log₂ H)),

since the subtracted term grows faster than log₂ log₂ H. Multiplying
the interaction allowance by any fixed C only changes the constant.
The missing test at b = 1 is automatic up to a constant factor.

## A limitation of the criterion

For the half-rank uniform matroid a union of blocks can reach within
b of half the ground set. Thus K(b) ≥ n/2−b, though ordinary selection
takes linear comparisons. In particular the padding converse limits
theorems based on this profile alone. It is no obstruction to combining
different predictors on different minors.
