# Rounding loses polynomial mass even on a single order

[Fixed versus fresh samples](../repair/UNIFORM_HALF.md) gives an upper bound uniform over orders for rank sums. [Approximate halving](../repair/HALF_COUNTS.md) only needs a small constant error fraction.

The [star obstruction](STAR_GRID.md) charges each key its worst error.
Here we charge only the **sum on the same order**. We allow errors
of either sign and a random choice of rounding. A random block of
leaves makes the problem visible.

Let f count the edges touched by a set of vertices in the complete
bipartite graph with N vertices on each side. It is a grouped rank
on m = 2N keys and v = 2N² labels, using a separate parallel pair
for each edge. Let g be any integer submodular function, z any
real modular function and q ≥ 2 real. Put H = f − qg − z.

**Theorem.** There is one distribution of strict orders, independent
of g, z and q, on which the expected total absolute marginal error
D = 𝔼 ‖ΔH‖₁ satisfies

    D = Ω(min(N^(3/2), q^(1/3) N^(4/3))).

If H is nondecreasing or nonincreasing we have the stronger

    D = Ω(min(N², √q N^(3/2))).

In the latter case D is simply the absolute difference of the
endpoint values. These bounds also hold after averaging over any
randomised choice independent of the order, averaging the right
side too if q varies. In particular some fixed order is expensive.

**Consequence.** Every [projected presentation](../repair/RANK_LADDER.md)
of this rank has L = Ω(N^(3/2)). Apply lower rounding at q=2.
After projection G₂/2 is integer submodular, and F−G₂ increases by
at most 2L in total. In fact **only odd coefficients** need be
charged. Apply rounding directly to the original presentation,
without introducing fresh visible bits. Even terms are unchanged,
so the sum of oscillations of odd terms plus the number of odd
modular coefficients must already be Ω(N^(3/2)). This allows any number of free implications
and hidden bits. More generally rounding in the quotient order
at q ≍ √N loses Ω(N^(7/4)) total mass. The desired two-call
volume is only O(N^(3/2)).

These are restrictions on numerical approximation. Position blocks
solve the example at square-root volume in
[two calls](../repair/GRID_RANK.md#decode-with-the-entire-answer).
The underlying instance only asks for cross comparisons.

## A separation for two calls

Consider a first call that realises a single lower estimate
q Δg + z ≤ Δf on all orders, charging B copies, followed by
count intervals from that estimate upwards. Charge the full sum
of interval widths, before any further deductions. This bill is at
least D, since the intervals must reach the truth. The first call
needs at least the sum of marginal ranges of g, as each key's
count varies by at most its number of copies. Here we assume g
is the actual grouped rank of the helper up to modular shifts,
with no nonlinear decoding.

Compare the order with the entire left side first to the order
with it last. The left marginal totals are N² and zero. Subtract
the two lower estimates. The shifts cancel, giving

    qB ≥ N² − D.

This also works with an upper estimate by reversing which errors
are used. Hence **B + D = Ω(N^(5/3))** for any common q ≥ 1.
Indeed D ≥ N²/2 suffices, and otherwise q ≤ N^(1/3) forces the
bound on B. For larger q use the one-sided theorem. This applies
to the numerical interval bill, including a pair of rounded ranks.
It does not forbid further narrowing by decoding the whole output,
clipping the estimates, or changing the first problem. The position
block method pays O(N^(3/2)) on the same family.

## Two scans

Call the two sides centres and leaves. Permute each side independently
and uniformly. Choose one side by a fair coin, put a uniformly chosen
prefix of it (length 0 through N) first, then the entire other side,
then the remainder of the first. This is the input distribution.

Let a(i,j) be the mean absolute H marginal of the next centre after
i centres and j leaves in these independent permutations. Let b(i,j)
be the corresponding mean for the next leaf. Each rectangle omits
the endpoint at which there is no next key of the relevant kind.
By counting just the middle runs of the scans,

    Σ a(i,j) + Σ b(i,j) ≤ 2(N+1)D.                             (1)

Write u(i,j) for the **signed** mean leaf marginal. For each i it
increases weakly in j. Indeed H is supermodular within each side
when the other side is fixed, since f is then modular. Couple the
two prefixes by holding out the tested leaf. Thus |u| ≤ b and
the signed means are monotone even if the absolute means are not.

## A block on which the centre is affine

Take 1 ≤ k ≤ N/8. Choose i uniformly from 0,…,N−1 and j uniformly
from ⌈N/4⌉,…,⌊N/2⌋ independently. Take the two prefixes as background
S, the next centre y and the next k leaves T. For each x in T test
whether its H marginal changes from S to S∪(T−x), and repeat from
S+y to S+y∪(T−x). Call x bad if either changes. Each change is
an increase of at least q, since the f marginal is constant within
the side and g is integer.

For a uniform test leaf of T the expected increase given i,j in the
first test is

    u(i,j+k−1) − u(i,j),

by exchangeability. For the second use i+1. For fixed i all signed
means in the middle range [N/4, 3N/4] have absolute value at most
(4/N) Σ_l b(i,l). Indeed a positive value persists to the right
and a negative value to the left. For large N there are at least
N/4 entries on the appropriate side including the value itself.
Averaging in i and using (1) gives

    𝔼 number bad ≤ O(kD/(qN)).

We can sharpen this by averaging in j too. The sum of the differences
over the j interval telescopes to the last k−1 values minus the
first k−1 values. Each is bounded by the same middle-range estimate.
Dividing by the interval length and averaging in i gives

    𝔼 number bad ≤ O(k²D/(qN²)).                                (2)

Now retain each member of T independently with probability 1/2,
giving U. These coins are drawn **after** the tests. The expected
absolute centre marginal |H_y(S∪U)| is O(D/N) by (1). Indeed given
the retained size l its mean at i,j is a(i,j+l), and every pair
of indices in this shifted rectangle has probability O(1/N²).

For a good leaf, equality at the endpoints and monotonicity force
its marginal to be constant throughout each of the two cubes.
Consequently, after fixing the bad coins, the centre marginal as a
function of the good coins is affine. The slope at x is the change
of the x marginal on adding y, by subtracting the four corner values.
It has form −1 + q times an integer, hence absolute value at least one.

## Pay for variation or for error

If the expected bad count exceeds k/4, (2) gives D = Ω(qN²/k).
Otherwise with probability at least half there are at least k/2
good leaves. In this event the conditional mean absolute centre
marginal is Ω(√k). To see this, centre the affine form by subtracting
its mean. The random part Z is a sum of independent fair signs
times half-slopes. Symmetry and the triangle inequality show adding
a constant cannot lower 𝔼|Z|. Its variance V is at least k/8 and
its fourth moment at most 3V² by expansion. Cauchy–Schwarz on
the event Z² ≥ V/2 gives probability at least 1/12 there.
If the affine form has constant sign, its mean magnitude is at least
half its range, hence at least k/4.

Comparing with O(D/N) gives respectively

    D = Ω(min(qN²/k, N√k)),
    D = Ω(min(qN²/k, Nk))    for one-sided error.

Use k of order min(N, (qN)^(2/3)) or min(N, √(qN)) respectively,
rounding down and respecting the N/8 ceiling. This proves both claims.

[Lean](../../LinearMatroid/RankLadder.lean) checks the minimum
change, nonzero slope for integer q and fourth-moment arithmetic.
The probabilistic proof, real scale extension and asymptotic bounds
are written arguments.
