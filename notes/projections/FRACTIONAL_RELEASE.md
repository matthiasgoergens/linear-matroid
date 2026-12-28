# What must a winning release hit?

A [short explanation](SHORT_RELEASE.md) names a few reference rows.
Whenever the label wins, at least one of them must have been released.
We can split the charge over many rows, or even over pairs. The
algorithm never has to find any of these charges.

Fix a strict cheap-first order and a reference basis B of size q.
Write F(T) for the free minimum basis after contracting B − T.
Release rows independently with probability p to obtain S. Solve
F(S) once and use the [two-row search](PAIR_ENERGY.md) to report

    H(S) = ⋃_{|J| ≤ 2} F(S ∪ J).

The extra work costs expected O(n) comparisons. All reports win
globally. The first solve still has to be paid for.

## A test for any hidden projection

Choose X ⊆ B in hindsight, before sampling. Take any quotient Q
of M/(B − X) on the remaining ground set. Thus all old spanning
relations persist. Set T = X ∩ S and let Y(T) be the free winners
of Q/(X − T). Greedy rank tests give

    Y(T) ⊆ F(T) ⊆ F(S),    |Y(T)| = r(Q) − r_Q(X − T).

For each possible winner y assign nonnegative weights aᵧᵢ to rows
in X and bᵧᵢⱼ to unordered pairs of distinct rows in X. Define

    cᵧ(T) = Σ_{i ∈ T} aᵧᵢ + Σ_{{i,j} ⊆ T} bᵧᵢⱼ,
    D = max_y (Σ aᵧᵢ + p Σ bᵧᵢⱼ),
    L(T) = Σ_{y ∈ Y(T)} max(0, 1 − cᵧ(T)).

Then

    p D E|H(S)| ≥ r(Q) − E r_Q(X − T) − E L(T).              (1)

In particular a cover need only work on typical winning releases.
Weights and X may depend on p. They must be fixed before S.

**Proof.** If y wins and i is released, forcing i on gives the
same outcome. Independence gives

    Pr[y ∈ Y(T), i ∈ T] = p Pr[y ∈ Y(T+i)] ≤ p Pr[y ∈ H(S)].

For a pair force both coins on, with factor p². Multiply by the
charges and sum, using 1 ≤ cᵧ(T) + (1−cᵧ(T))₊ on each win. This
proves (1). With no pair charges one extra release suffices.

For a fixed y, a zero-loss integral row cover is exactly a spanning
explanation. Indeed if A misses some winning release, contracting
A and the cheaper prefix cannot span y. Conversely if they do not
span y then X − A itself wins y. Fractional row covers are the LP
relaxation of this hitting problem. In particular the entire
[multiscale sufficient condition](SHORT_RELEASE.md) holds with
the minimum fractional cost in place of the shortest explanation
length. At cutoff d set charges to zero for expensive winners,
so L is at most their count. All subsequent inequalities are unchanged.

## The cost of a hidden dense core

For the [marked improving graph](../certificates/DENSE_RANK_COVER.md)
put X = B − D₀ where D₀ are the marked rows. Contract the marked
columns C as well, retaining them as loops in Q. If each remaining
column has at most d improving neighbours outside D₀, with d ≥ 1,
each winner has an integral cover of size at most d. A row uses
itself. A column uses its improving neighbours, since all other
fundamental neighbours are contracted or cheaper.

Writing R(T) = r_M((B − T) ∪ C) − |B − T|, (1) gives

    d E|H(S)| ≥ |X| − E R(T)/p.                               (2)

Indeed X spans Q and the free rank is |T| − R(T). We need no
private neighbours and no reconstruction of the marks. The price
is the training solve. Charging r_{M/D₀}(C) in place of R(T) can
be wasteful. If C consists of copies of h distinct rows in X,
E R(T) = ph. At the other extreme, if C is in general position
over the rows with projected rank h, R(T) = min(h, |T|).
A constant rank fraction can then swallow almost the whole sample.

For example, a sufficient condition for the general linear bound
is that on every two-base input one can choose B in expected linear
comparisons such that at some fixed p and d the expected right
side of (2) is at least δq, where

    4d p (1 + ceil(log₂(1/p))) ≤ δ.

The [recursive training bill](SHORT_RELEASE.md#paying-the-full-bill)
is at most 2p(1 + ceil(log₂(1/p)))q in expected child labels,
at most half the expected decisions. The same recursive argument
applies with this factor. We have no universal choice of B.

## What failure looks like

Take Q = M and X = B. Suppose E|H| ≤ Kpq. Choose y with probability
μᵧ/(pq), where μᵧ = Pr[y ∈ F(S)]. This is the distribution seen
by weighting samples by their size and choosing a uniform winner.
At least half this mass has Pr[y ∈ H] ≤ 2K μᵧ, by summation.
For each such y, sample S conditional on y winning. Simultaneously
for every row and every distinct pair,

    Pr[i ∈ S | y wins] ≤ 2Kp,
    Pr[i,j ∈ S | y wins] ≤ 2Kp².

One may shrink each sample to any inclusion-minimal release winning
y and retain both inequalities. Thus small output forces a
distribution over actual minimal witnesses with bounded one- and
two-row probabilities. This conclusion is per winner. It does
not assert independence between rows or a disjoint packing.

## A quadratic gap on two binary bases

Here is a separation at the same B and X = B. For even m take
m coordinate rows over the binary field. Make m/2 sparse columns
by independently throwing four copies of each coordinate into
uniform slots among the m/2 columns. Add the copies modulo two.
Total support is at most 4m.

For some absolute δ > 0 we can arrange that every nonzero vector
orthogonal to these columns has support greater than δm. Indeed
for a fixed support of size s ≤ δm, even parity in every slot
requires all 4s throws to land in at most 2s slots. The probability
that any such support exists is at most

    Σ_{1 ≤ s ≤ δm} binom(m,s) binom(m/2,2s) (4s/m)^(4s)
      ≤ Σ_{1 ≤ s ≤ δm} (16 e³ s/m)^s < 1

for δ sufficiently small, by comparison to a geometric series.

Keep a basis of these columns and extend it to a second basis.
For the next floor(m/4) choices, avoid the current span plus all
vectors of weight at most m/100. This is possible for large m.
The span has at most 2^(3m/4) members and the ball has at most
(m+1)(100e)^(m/100) members. Complete arbitrarily. Put this second
basis first in construction order, followed by the coordinate rows.

Every second-basis column wins. Each of the floor(m/4) specially
chosen columns needs more than m/100 rows to explain it over its
prefix, giving quadratic total integral price. Yet the initial sparse columns cost at most
4m altogether, and every later winner has fractional cost at most
1/δ. Indeed if it wins on T, it is outside the span of the prefix
and the unreleased coordinates. A linear functional vanishing on
that span and nonzero on the winner has support inside T and is
orthogonal to the initial columns. Hence |T| > δm. Assign weight
1/(δm) to each coordinate.

This separates the two prices, without claiming a hard optimisation
instance. In particular very small samples here mostly see the
initial sparse columns.

[Lean](../../LinearMatroid/FractionalRelease.lean) proves the weighted
single-row estimate with arbitrary unpaid mass and the distinct-pair
probability estimate. The matroid interpretation, recursion and
existence example are written proofs.
[Tests](../../scripts/check_fractional_release.py) check all choices of
marks on 100 seeded binary inputs at ranks three and four.
