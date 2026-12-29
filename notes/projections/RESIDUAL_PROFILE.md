# Measure competition by expected rank after contraction

Fix any random contraction C on a ground A of rank s. Its law is
independent of the hidden order. Let F(C) be the free greedy answer
in A/C, excluding contracted elements, and put

    f(H) = E [r(C ∪ H) − r(C)],      t = f(A),
    μₑ = Pr[e ∈ F(C)].

The function f is available with **zero weight comparisons**. We
can compute it by enumeration. It measures how many slots H can
occupy after contraction, accounting for all dependencies with C.

## Exact worst concentration

For each H we have

    max over orders Σ_{e in H} μₑ = f(H).

Indeed the captured labels are independent in A/C. Putting H first
attains equality for every C simultaneously. More generally μ is
the vector of greedy increments of f along the order, by subtracting
consecutive prefix ranks and averaging. Consequently

    max over orders of the sum of the m largest μₑ = max_{|H|=m} f(H),
    max over orders Σₑ (μₑ − u)₊ = max_H [f(H) − u |H|]            (1)

for any real u. Exchange the two finite maxima. For u ≥ 0 we may
restrict the second maximum to independent H by taking a basis of H.
Different m or prices can require different orders.

If the winner set W is fixed in advance and only its internal order
varies, the same identities hold with H restricted to W for m ≤ s
and u ≥ 0. Indeed F(C) ⊆ W always, and any H ⊆ W can go first
followed by W − H and then the outsiders.

## A stronger rank saving, sharp up to two for variation

Suppose C always has rank k, so t = s−k is integral. Set

    ρ(W) = t − max_{H ⊆ W, |H|=t} f(H)
         = min_{H ⊆ W, |H|=t} E [s − r(C ∪ H)].

Write g = E |F(C') − F(C)| for independent draws on the same order.
Then

    ρ(W) ≤ min over orders with winners W of g ≤ 2ρ(W).           (2)

For the lower bound condition on H = F(C') and apply the capture
bound. For the upper bound put a maximiser H first, then complete
W first as above. Each draw misses ρ(W) elements of H in expectation.
Use the triangle inequality through H. Dropping the restriction
to W gives the same theorem minimised over all orders. Thus we can
test for guaranteed variation without knowing even one winner.

For the singleton selector of [greedy contraction](GREEDY_CONTRACTION.md)
at k > 0 this gives E|Z| ≥ ρ(W)²/(2k). This applies to the actual
law produced by the selector or a limit of such laws, since all
quantities are continuous in its finite output distribution. A
different law with the same marginals need not give the same ρ.
For independent k-sets with marginal vector x it always dominates
the previous defect δ. For every S and H of size t,

    s − r(C ∪ H) ≥ |C ∩ S| + |H ∩ S| − r(S),

by bounding rank outside S by the number of remaining labels counted
with multiplicity. Average, maximise over S and minimise over H.

**Strict separation.** Take two disjoint triangles (two copies of
the rank-two uniform matroid on three elements). Mark two rows in
each, contract a uniform pair from the four rows and put the two
unmarked elements first. The latter pair H has zero fractional
overload since half on each row and one on each unmarked element
is a fractional basis. Yet *every* pair of labels has expected
rank deficit at least 1/3. Each is spanned with probability at
least 1/6 by contracting both rows of its triangle, and spanned
labels add no rank. The unmarked pair attains equality. On b
disjoint copies with independent choices we get δ = 0 and even
the order-free ρ = b/3 by the same count. The selector is greedy
on a direct sum of rank-two uniform matroids on four rows each.

## A test for the general linear bound

On a two-basis instance of rank q choose a reference basis B,
then independently release each row with probability p = 2^(−j),
contracting the rest. Here t = pq is a mean. Put L = j+1 for a
fixed positive integer j. A sufficient unweighted test is

    max_H [f(H) − |H|/(128L)] ≤ pq/6.                            (3)

Indeed at μₑ > 1/(64L), at least half that mass contributes to
(1). Thus at most pq/3 of the mass is frequent, exactly what
[the recursive overlap argument](RELEASE_OVERLAP.md#a-sufficient-condition-with-logarithmic-loss)
requires. The same proof allows choosing B after O(q) expected
comparisons and imposing (3) **only for H contained in the true
winner set**, in expectation over the choice of B, taking the
maximum inside the expectation. If this works on every two-basis
instance for one j, general expected linearity follows.

This test alone cannot work blindly on all matroids. For a uniform
matroid any q outsiders span after contraction. Even a much smaller
set of about 2pq outsiders captures nearly all projected mass as
q grows at fixed p. In the other direction, if every element is
spanned by at most d rows of B, each contributes at most dp to
f(H) by the union bound on releases, so (3) holds for dp ≤ 1/(128L).
The point of (3) is that it also counts saturation among many labels
each having large support. One may have up to pq/6 arbitrary dense
columns in addition to these sparse ones.

[Lean](../../LinearMatroid/GreedyContraction.lean) verifies the rank
bound on every draw and equality for a cheap prefix. The extrema,
averaging and application of the overlap theorem are written arguments.
[The checker](../../scripts/check_greedy_contraction.py) tests the
profile on all 1,395 eligible four-label matroid pairs (12 strict
improvements over δ), and checks all 720 orders of the separation.
