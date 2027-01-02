# A moving band of winners makes the smoothing error sharp

The [smoothing lemma](SMOOTH_RELEASE.md) bounds expected misses by
10 q p²/b using a large training answer and all single additions
to the pilot. What if we check every pair instead? Or every triple?

**Theorem.** Fix 0 < b ≤ 1/8 and integer t ≥ 4, with p = b/t.
For all sufficiently large q there are binary matroids on two
bases of size q, with a fixed order, for which

    E |F(A ∪ T) − (F(K) ∪ ⋃_{|J|≤h} F(A ∪ J))|
        ≥ q p²/(256 b).                                        (1)

Here A,T,K are the original smoothing draws, with K the entire
larger training mask. One may take h = floor(√q). Even the union
over **all** small additions to A, regardless of whether the test
contains them, leaves this many misses. Thus a better exponent in
p/b needs different information or a different way to use the
errors. This is a lower bound on a particular forecast, not on
comparisons. In fact [three shared price cuts](QUOTA_FORECAST.md)
solve a large batch on these examples in expected linear comparisons.

## A private column can need many rows at once

Use the binary family in that note with k = floor(bq/2), independent
fair bits and order

    W columns first, then x₁,…,x_{q−k}, then all reference rows.

Let w_i denote row i of W. A private column x_i wins on release
S precisely when

    i ∈ S and w_i belongs to the span of {w_j : j ∈ S, j > i}.  (2)

Indeed the W columns have all arrived. Modulo them each private
column is just its coordinate unit. Earlier private columns remove
all earlier released coordinates. On the remaining coordinates,
the unit at i belongs to the column space of W exactly when a
linear functional vanishes on the later released rows and is one
on w_i, which means w_i lies **outside** their span. In that case
x_i loses. For an unreleased i it loses automatically.

## Many coordinates cross the same threshold

Condition on any grid point of the smoothing experiment. The pilot
has rate a in [b,2b], and the test independently has rate p. Write
u = a+(1−a)p. The larger training release K contains A, is
independent of T, and has product rate at most 6b. For a private
index i put l = q−i. Consider the indices satisfying

    (k+pq/64)/u ≤ l ≤ (k−pq/64)/a.                              (3)

There are at least qp/(32b) such indices for large q. The width
before rounding is

    [k(u−a) − (pq/64)(u+a)]/(au).

Use k ≥ 0.49bq, u−a ≥ 3p/4, u ≤ 9b/4, a ≤ 2b. Both endpoints
lie between k and q−1 for large q. The band shifts with the grid,
but the matrix and order do not.

With probability at least p/4 we have i ∈ T − K. Independently,
except with probability o(1), the later rows in A number at most
k−pq/128 and those in A ∪ T number at least k+pq/128. This follows
from (3) by variance at most q for each count. All limits take q
to infinity at fixed b,t.

Before conditioning the random matrix, the larger later set spans
the full k-space except with probability at most 2^(−pq/128), by
a union bound on nonzero annihilating functionals. On the smaller
set, even adding any h later rows cannot span w_i except with
probability at most

    (h+1) q^h 2^(h−pq/128) = o(1).

Indeed for each proposed addition the later rows are independent
of w_i. This union bound allows choosing additions after seeing the
whole matrix. With the stated counts and outside these exceptional
matrix events, (2) gives a winner on A ∪ T absent from F(K) and
from every local report.

## Fixing one matroid

The expected number of indices lost to count or matrix failures
among all candidates in (3) is o(q), averaging over the grid,
masks and matrix. Conditioning on a nonsingular bottom block and
the simultaneous rank guarantee of [the companion theorem](QUOTA_FORECAST.md)
preserves this o(q) bound, since that matrix event has probability
bounded away from zero. It does not change the mask law or the
band. Consequently the conditional expected misses are at least

    qp/(32b) · p/4 − o(q) ≥ qp²/(256b).

Fix one such matrix attaining at least the mean. The example
also works with every fixed h simultaneously once q is large
enough for that h. With m = 1/p an integer and T running over a
uniform colouring, linearity gives Ω(q/t) expected total misses.
No independence across colours is required.

[Direct binary scans](../../scripts/check_projection_cuts.py) test
(2) in the specified order. [Lean](../../LinearMatroid/ProjectionCuts.lean)
checks the band width inequality and the scalar threshold implication.
The random binary argument, including the simultaneous bound over
extensions, is a written proof.
