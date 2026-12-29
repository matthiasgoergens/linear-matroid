# Turning local optimum bases into a low-rank representation

[Fresh training](FRESH_BLOCKS.md#a-layout-application-without-matrices) gives expected linear comparisons for Q = O(n) on arbitrary matroids, using no representation.

Take a matroid represented over any field and a layout of n ≥ 1
labels. Use its layout-greedy basis B as rows, writing the matrix
as [I | A]. The actual price order is unrelated, with public tie
breaks. Structural computation is free. We count price comparisons.

Pad the layout on the right to a power of two with empty positions.
At each dyadic interval with halves U,V do one test.

* Release the rows in U and the nonrows in V. Contract all other
  rows and delete all other nonrows. Let k count the winning nonrows.

Write Q for the **maximum over levels of the sum of k² on that
level**. Put H(t) = 1 + log* max(2,t) and L(t) = H(t) log₂²(2H(t)).

**Theorem.** Exact minimum basis optimisation takes expected

    O(n L(2 + Q/n))

comparisons on every order. Neither Q nor any tests are given.
In particular Q = O(n) gives **linear comparisons**. Even the
representation need not be provided if we have free independence
tests and know representability, as discussed below.

A sufficient condition uses just **one release per level**. Release
the union of all test sets at that level and put back contracted
rows. Its area is the sum over layout prefixes of the rank minus
the number of lifted winners. If every such release has area at
most D, then Q ≤ D. Thus linear maximum [release area](RELEASE_AREA.md)
suffices. We do not need a bound over all releases. A bound on the
area of the final optimum alone is a different hypothesis.

## One test determines an optimal completion

Only the entries A[b,x] with x cheaper than b matter. For any price
prefix P, the rank is the number of rows in P plus the rank of the
rectangle with rows outside P and nonrows inside P. Every entry of
this rectangle matters in the stated sense. Hence changing any
other entries, even all together, preserves every greedy increment.
This remains true after restricting to any submatrix in the same
basis coordinates, so all releases from B are preserved.

Consider **any** rectangle R × C. Release R and C. Let Y be the
displaced rows and Z the winning challengers. Then |Y| = |Z| = k
and A[Y,Z] is nonsingular. Replace this rectangle by

    A[R,Z] A[Y,Z]⁻¹ A[Y,C],                                  (1)

using zero when k = 0. This needs only the two sets. There is no
sorting of pivot labels and no need to learn which entries matter.

Indeed (1) agrees on Y and Z. For b outside Y and x outside Z, a
discrepancy means that adjoining b and x to the pivot gives a
nonsingular square, by elimination. Thus replacing b by x in the
test optimum is feasible. Optimality forces b cheaper than x.
Consequently (1) is an admissible rank-k completion. Its rank is
minimal by the [ordered matrix lemma](ORDERED_MATRIX.md). The
important algorithmic point is that the unordered optimum alone
gives all coefficients, even when many unspecified entries of the
original rectangle were nonzero.

## All scales at once

Fix a power of two m ≥ 1. Run the tests at all node sizes s > m
in **one batch**, each with its original row basis as forecast.
Even though nodes nest, the rectangles are disjoint. Each row and
column in different size-m cells separate at their least common
ancestor. The reverse rectangle, with row in V and challenger in
U, is already zero because every challenger is spanned by earlier
layout rows. Apply (1) independently in each tested rectangle.
Leave the size-m cells unchanged. Call the resulting matroid J.

The optimum of J is exactly the one sought. From here on, solve
**J itself**, including in all recursive calls. Minors that force
decisions contrary to B need not agree between J and the original.

Let a_s be the sum of k at size s. There are at most 2n/s tests at
that size, so a_s ≤ √(2nQ/s). The [uneven batch theorem](../batches/LOCAL_CORE_BILL.md)
costs O(n + Σ k b(k)L(k)) where b(t) = 1 + log₂ log₂(2+t).
Since b(s)L(s) = O(s^(1/4)), the total is

    O(n + √(nQ) m^(−1/4)).                                   (2)

For a dyadic cell size t ≥ m, **every union of cells** in J has
connectivity at most

    K(t) = 2 Σ_{s>t} a_s ≤ O(√(nQ/t)).                         (3)

Indeed connectivity is the sum of the two crossing matrix ranks,
by projecting away the identity columns on each side. Every
contributing rectangle belongs to a node strictly larger than t.
A tile contributes at most its rank to each direction, giving
the factor two by subadditivity of matrix rank. This bound passes
to all minors of J on the inherited partition.

## Solving the resulting instance

Use the [multiscale repair account](../repair/SCALE_REPAIR.md#general-comparison-account)
with parameter 2. At recursion depth j use cells of size t_j = m 2^(8j)
and stop at the first depth with t_j ≥ n. In an m'-label minor,
the local block solves by [FLOOD](../general/FLOOD.md) cost expected
O(m' L(t_j)) = O(m' 2^j L(m)). This follows even from
H(m 2^(8j)) ≤ H(m) + O(j+1). At the last depth solve the whole
minor at the same rate. The local cut prediction incurs at most
twice the connectivity bound in wrong bits. Thus the telescoping
account costs, up to constants,

    L(m) [n + Σ_j 8^j √(nQ/t_j)].

The geometric ratio in this sum is 1/2.
The resulting bill is O(L(m) [n + √(nQ/m)]).

Take m the next power of two at least (1 + Q/n)². Together with
(2) this proves the theorem for a known bound. For unknown Q try
increasing rate budgets 1,2,4,… up to a power of two covering
L(2+n). At budget R choose the largest dyadic m up to the padded
size with L(m) ≤ R, skipping empty choices. Allow a sufficiently
large constant times nR comparisons, then abandon that trial.
At the last trial solve the original problem directly by FLOOD
with no cap. Once the rate
covers the target m (clipped at padded size), success probability
is at least 3/4 by Markov, with fresh coins per trial. The
geometric cost before this and the decaying expected tail give
the claimed rate. Clipping skips every test and permits a direct
solve. One may use integer ceilings throughout.

The linear case has a shorter proof independent of FLOOD. Fix m = 1,
use the [earlier batch bound](../batches/BATCH_CORRECTION.md#a-second-bound-for-uneven-error-counts)
with b(s)³ = O(s^(1/4)) in (2), and sort the local blocks in the
multiscale account. Their comparison rate is O(1+j) = O(2^j).
This gives O(n + √(nQ)) without tuning or guessing.

## Relating Q to movement

In one test pair the lost rows with the new winners in layout
order. All pairs cross the midpoint, hence their total length is
at least k² by distinct endpoints. In the simultaneous release of
that level, the free basis in layout order consists of the free
rows. Its interval minor at each node is the original test there.
Earlier free rows span all earlier free labels, and later free rows
are independent over the prefix, so contracting those later rows
instead of deleting them has no effect inside the node. By
[interval monotonicity](LAYOUT_SLACK.md#why-errors-do-not-propagate-down-the-recursion)
the simultaneous deficit at each internal gap dominates the
corresponding test deficit. Frozen rows cancel in the lifted
deficit. Sum over disjoint intervals to obtain Q ≤ D.

## Scope and verification

With no representation in hand, enumerate rank tables of candidate
surrogates by free structural search. Require agreement with the
original ranks on every prefix of every order compatible with the
test answers, and the connectivity bounds for the specified cells.
One can check compatibility by enumerating orders. The construction
above proves existence since it works simultaneously on all those
orders. This also yields a conditional algorithm for abstract
matroids whenever such a surrogate exists. I do not know a proof
of that existence in general. No efficient running time is claimed.

[Lean](../../LinearMatroid/TilePivot.lean) proves the binary exchange
argument and entry agreement given the pivot equations and absence
of improving exchanges. [ScaleRepair](../../LinearMatroid/ScaleRepair.lean)
checks the multiscale recurrence. The field argument and algorithmic
composition are written proofs. The [binary test](../../scripts/check_tile_pivot.py)
checks the replacement, area inequalities and greedy answers. It
also compares all releases in the five-label cases.
