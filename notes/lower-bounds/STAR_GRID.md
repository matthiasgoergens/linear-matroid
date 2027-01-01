# A star obstructs integral rounding of marginal values

[Aggregate loss](AGGREGATE_GRID.md) also gives a polynomial obstruction when we sum on one order and allow random estimates.

The [two-call reduction](../repair/GRID_RANK.md) suggests approximating
a scaled rank by an integer submodular function, then solving just
the uncertain count intervals. Even allowing arbitrary modular
offsets, this fails if we charge for **uniform numerical accuracy**
at each key. The example below separates that requirement from
the actual two-call test.

## The obstruction in one row

Give a centre y and n leaves one edge per leaf. Let f count the
edges touched by a set. For any integer submodular g write gᵢ(S)
for its marginal at i, and similarly for f. Assume for all legal
steps (here all subsets avoiding i)

    |fᵢ(S) − zᵢ − q gᵢ(S)| ≤ E,

with arbitrary fixed real offsets and real q ≥ 2. Then

    n ≤ 4E (1 + 4E/q).                                         (1)

There is no monotonicity requirement on g. In particular, for
half the coverage function the best possible worst marginal error
in rounding to an integer submodular function is Θ(√n).

**Proof.** Grow a set S of leaves. At each remaining leaf x let

    aₓ = gₓ(S),    bₓ = gₓ(S+y),    dₓ = aₓ−bₓ.

Both a and b decrease weakly as S grows. Each varies by at most
2E/q because the corresponding f marginals are constant, respectively
one and zero. The integer dₓ is nonnegative. By equality of the
two path sums on a square it is precisely the drop in g_y when
we take x. Track

    e(S) = q g_y(S) + z_y − (n−|S|).

It stays in [−E,E]. Taking x changes it by 1−q dₓ.

First keep taking leaves with d = 0 until none remain. Then take
leaves with d > 0 until none remain. Repeat these two phases.
A zero phase increases e by one per step. A positive phase decreases
it by at least one per step. Hence a pair of phases removes at most
4E leaves. Each surviving leaf had d > 0 at the midpoint and d = 0
at the end. Since a and b cannot increase, their sum has fallen
by at least one. No leaf can survive more than ⌊4E/q⌋ pairs.
This proves (1), including the final pair.

To match the order at q = 2, let L = ⌈√n⌉ and let dₖ alternate
in blocks of L zeros and L ones, starting at k = 0. Define the
marginal of y at k leaves to be ⌊n/2⌋ − Σ_{j<k} dⱼ. Define
the next leaf marginal without y to start at zero and decrease
by one at every transition from one to zero in d. With y present
subtract dₖ from that marginal. Both leaf sequences are nonincreasing,
and y has nonincreasing marginal. These prescriptions integrate
by summing the first sequence and adding the stated y marginal
when present. They give a submodular function. The y error in
half units is at most 1+L, and each leaf error at most 2+n/L.
Adding modular offsets can make all increments nonnegative.

## Even a sum of error budgets fails at every scale

Use the complete bipartite graph with N vertices on each side.
Each edge gives an independent parallel pair, one label at each
endpoint. Group labels by vertex. Thus v = 2N², m = 2N and the
grouped rank f is edge coverage. Allow a different error budget
Eᵢ at every vertex, and give g marginal ranges bᵢ. For **any**
common q ≥ 1, any offsets and any integer submodular g,

    Σᵢ (bᵢ + Eᵢ) = Ω(N^(5/3)).                                 (2)

The target √(mv) is only 2N^(3/2). At q of order √N the error
term alone is Ω(N^(7/4)).

Indeed let T be the average of bᵢ + Eᵢ. At least half of each
side have cost at most 4T. Choose one such centre on the left
and all such leaves on the right, leaving every other key absent.
The restricted f is a star plus a modular function. At the centre
the target marginal varies by at least N/2, so

    N/2 ≤ 4qT + 8T.

This suffices for q < 2. Otherwise (1) gives

    N/2 ≤ 16T (1 + 16T/q).

If T is already linear in N we are done. Otherwise, for T < N/64
we have T² ≥ Nq/1024 and qT ≥ N/16. Multiply to get T³ ≥ N²/16384.
For the assertion about errors alone run the star argument choosing
the vertices by Eᵢ alone, using the same inequality with their
average in place of T.

## The distinction that matters

The family is easy for the [whole-vector two-call test](../repair/GRID_RANK.md#decode-with-the-entire-answer).
Ignore the sides. Give every key at position k, starting at zero,
the label ⌊(2N−1−k)/L⌋ with L = ⌈√N⌉. The labels integrate because
the sequence depends only on position and is nonincreasing. In the
first solve we learn **the entire membership of each position block**.
The number of earlier opposite-side vertices is known up to L,
so one more solve uses O(NL) volume. The first uses O(N²/L).
This uses the whole first answer to narrow each interval. The
single-coordinate range eᵢ in (2) of the two-call note can itself
be large here. Even sorting the keys is cheap at this density.

Thus the obstruction applies to numerical scaling, including the
idea of repairing a fixed per-coordinate envelope around the scaled
answer. It leaves open decoding with all coordinates, using several
scales, or controlling error in expectation separately on each order.
The [weighted price algorithm](../repair/WEIGHTED_BRACKETS.md) already
handles this example by taking each edge as a rank-one term.

[Lean](../../LinearMatroid/StarGrid.lean) proves the two-phase bound
for arbitrary state spaces satisfying the displayed progress and
monotonicity conditions. Translate a and b separately at each leaf
by their minima, putting the difference in the offset. Use
⌊e+E⌋ for the nonnegative integer error, limit ⌊2E⌋ and
k = 1+⌊4E/q⌋ for the strict leaf budget. The translation from
submodularity, construction and bipartite corollary are written proofs.
