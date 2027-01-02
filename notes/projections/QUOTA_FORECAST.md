# Three shared price cuts for a batch of projections

[Learning the cutoffs](../prediction/GROUP_CUTS.md) allows an unknown cap and arbitrary groups when the firsts and extras are known.

A binary example shows why adding pair reports to the
[smoothing lemma](SMOOTH_RELEASE.md) cannot in general make its
quadratic error cubic. Yet on the same examples, three shared
selections and one repair suffice to compute a large batch of
projections exactly in expected linear comparisons. The error
obstruction is [proved separately](MOVING_BAND.md).

## A forecast from a common lift

Minimise in strict order with public ties. Let M have rank s and
let N be an easier matroid on the same ground. Suppose M and N
are quotients of a common matroid L, with r(L) − r(N) ≤ k.
In particular every greedy winner of M or N wins in L.
Call the winners of N firsts and all other labels extras.
Assume s ≤ r(N)+k. Along the actual price prefixes X suppose

    r_M(X) ≥ min(s, |X|, r_N(X)+k) − d.                       (1)

The expression before subtracting d is an upper bound by the lift.
Predict by suppressing all extras after the cheapest k of them,
then taking the cheapest s remaining labels. This takes linear
comparisons given the firsts. **At most 2d winners are missed.**
The prediction need not be independent.

Indeed at most k true winners can be extras since they all belong
to the difference of the L and N answers. If the first s positions
have at most k extras, (1) gives at most d misses. Otherwise:

* At the kth extra, at most d labels so far have been rejected,
  by (1). Hence at most d true winners can be later extras.
  For k zero use the empty prefix.
* At the (s−k)th first, the scan has at least s−d true winners,
  again by (1). The cutoff is after the first s positions.

The forecast takes exactly these k extras and s−k firsts. Every
omitted true winner is either a later extra or beyond the second
cut. Only these two rank estimates are needed in this case.

This extends the [exact two selections](../structure/ONE_CAP.md)
to additive rank error under a common lift. Rank error alone
can allow [disjoint greedy answers](../trees/RANGE_RELEASE.md).
The bound also works with a direct guarantee of at most k winning
extras in place of a common lift.

## A binary family and all its projections

Use q reference rows e_i, the unit vectors. In addition put

* k columns of a q by k binary matrix W,
* q−k private columns x_i = e_i + W h_i, one for i ≤ q−k.

Suppose the bottom k rows of W are nonsingular. Then the additional
columns are a second basis, since the W parts of the private columns
can be eliminated. Allow **any** strict interleaving of all 2q
prices. For a set S of released rows, contract the other rows.
Equivalently keep coordinates in S. Free labels are all additional
columns and the released rows. Put s = |S|.

For N use a partition matroid. Row i and its private column when
present form a unit class if i is released. Unreleased private
columns and W columns are loops. Thus the firsts are precisely the
cheapest available representatives of released coordinates.
For L stack the vectors representing N above the k coefficient
coordinates (zero on rows, h_i on private columns, unit vectors on
W columns). Projection onto the top represents N. Adding the
restricted W times the bottom to the top represents M on this
release. Thus both are quotients and the rank gap is at most k.

**Simultaneous rank guarantee.** There exist binary examples with
d = O(√q) in (1) simultaneously for all releases and every order.
In fact for independent uniform bits in W and the coefficient
matrix this holds with probability 1−exp(−Ω(q)), even conditional
on the bottom block being nonsingular.

Here are details since the quantifiers matter. Work before conditioning
and fix a release and any subset of free labels. Let f count represented
released coordinates, e the number of extras in this subset. Choose
a row as representative whenever available, otherwise the corresponding
private column. Clear the top entries in the other columns. Their
coefficient vectors are distinct designated coordinate vectors
(from W labels) and independent uniform k-bit vectors (one per
remaining private label). With probability at least 1−2^(−D(D−1))
their span has dimension r ≥ min(k,e)−D. Indeed quotient out the
designated coordinates and apply the random matrix estimate below.

Condition on all coefficients. Write V for this r-dimensional span,
C for the representative coefficient matrix, and J for the injection
of f distinct unit vectors into the released space. The rank in M
is the rank of the map

    (v,u) ↦ Jv + W_S(Cv+u),       v in F₂^f, u in V.

On a subspace of its kernel the map (v,u) ↦ Cv+u must be injective,
since otherwise Jv = 0 forces v = 0 and then u = 0. Thus a fixed
l-dimensional subspace lies in the kernel with probability at most
2^(−sl), by exposing the random map W_S on l independent vectors.
There are at most 2^(l(f+r−l+1)) such subspaces, counting ordered
bases and dividing by at least 2^(l(l−1)) bases per space.
At l = max(0,f+r−s)+D the failure probability is at most
2^(−D(D−1)), giving rank at least min(s,f+r)−D. The same counting
argument for a uniform rectangular matrix proves the earlier estimate.

Take D = ceil(3√q)+2 and union bound over at most 2^(3q)
release/subset choices. This proves (1) with d = 2D. The bottom
block is nonsingular with probability bounded below by a positive
constant by exposing independent columns in succession.

## A batch costs only three shared selections before repair

Assume (1) for this family with any d. Give m masks each distributed
as independent release coins of the **same** rate ρ. Different masks
can be arbitrarily dependent. Fix the order before drawing them.
Write H = 1 + log* q and P = H log₂²(2H).

**All m answers together** take expected

    O(q + P m (d + √q))                                         (2)

weight comparisons. In particular the binary examples above allow
m = O(√q/P) projections in expected O(q) comparisons. This includes
all classes of a uniform random colouring up to that number, with
no common pilot needed. The bound is about comparisons. Even writing
the answers can cost more than linear time.

Compare each private pair once. The identity of a first when
released is now known. For any price prefix the expected counts
of free labels, firsts and extras are sums of known nonnegative
weights on individual labels. A private column is always free,
a row is free with probability ρ and W labels are always free.
The cheaper label per coordinate has first probability ρ and all
others zero. Subtract to obtain extra weights.

Find the shortest prefixes A,B,C where the respective expected
counts reach

    ρq free labels,      max(0,ρq−k) firsts,      k extras.

Zero targets use the empty prefix. There are always at least k
extras. Weighted selection by median partition costs O(q) per
cut and another scan identifies the prefixes. Expected overshoot
is at most one. For each realised mask forecast the firsts in the
**longer** of A,B and the extras in the **shorter** of A,C.

To see why, let f,e be counts in the first s free positions.
The ideal forecast of Section 1 has class sizes

    max(f,s−k),       min(e,k).

Both classes take their cheapest labels. At A the two realised
counts differ from f,e in total absolute distance exactly by the
free-length discrepancy from s, by nesting. At B and C compare
the respective realised counts with max(0,s−k) and k. Each of
these three discrepancies has expectation O(√q). At a fixed cut
each count is a sum of independent row contributions of range at
most one, as is s. Apply the variance bound and triangle inequality.
Max and min preserve the largest error, and the class prefixes
remain nested within each class. Thus each forecast has expected
O(√q) bit differences from the ideal forecast and O(d+√q) from
truth.

Sum predicted wins by original key, then use
[sparse count repair](../repair/ROOT_REPAIR.md) once. The total
absolute count error is at most the total bit error. Counts determine
all answers by uniqueness of the component optima and unweighted
search. This proves (2) without assuming any independence between
different masks. On one fixed mask the ideal two-selection forecast
alone gives O(q + Pd) expected comparisons for exact recovery.

[Lean](../../LinearMatroid/ProjectionCuts.lean) checks the outside
winner budget from greedy containment, the two-cut loss arithmetic
and stability of the class counts. The rank construction, expectation
bounds and algorithm are written proofs. [Direct tests](../../scripts/check_projection_cuts.py)
exercise 43,008 binary projection scans, including arbitrary interleavings.
