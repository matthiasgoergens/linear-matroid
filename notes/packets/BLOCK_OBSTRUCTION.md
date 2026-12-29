# A limit on witnessing many errors by restoring endpoints

[Distinct donors](BLOCK_CELLS.md) charged each false winner x to a
later false winner y in its packet. We restored x to true time and
kept y at proxy time. Can a cleverer random choice of restored sets
remove the locality assumption?

**No, for this proof step.** There are examples with n/2 false
winners where even the best single restoration permits only o(n)
such pairs. This holds for *any* assignment of intermediate times
respecting the comparison order, even chosen with full information.
We count distinct targets x and allow unlimited reuse of donors y.

The matroid is a direct sum of parallel pairs. One comparison per
pair solves it. We exhibit an extension with many actual inversions
below. There is no lower bound here for optimisation, or even for
finding inversions without insisting on the two timestamps.

## The precise test

Let w be the true positions, t ≤ w a proxy clock nondecreasing on
the partial order P, and D the proxy winners that lose in reality.
Use a public linear extension for timestamp ties. Choose any
P-monotone s. A paid target is an x in D for which some y in D
in the same packet satisfies

    s(x) = w(x) < t(y) = s(y).

With t ≤ s ≤ w such a pair witnesses a loser before a winner
by [diminishing returns](../../LinearMatroid/PacketSplice.lean).
Our bound does not need these two inequalities on the other clocks.

For any fixed B ≥ 2 we use B consecutive equal chunks per packet.
For h levels put d = 2B and N = d^h. The fraction of D paid in
any one order is at most

    (1 + ceil(2d ln h)) / h.                                    (1)

Thus even if B is a very large constant, a bounded collection of
orders or an averaging argument requiring a constant probability
per target cannot suffice. This concerns these supplied clocks.
The algorithm is free to prepare different clocks.

## One packet per offset

At level i = 0,…,h−1 divide the N integer coordinates starting
at zero into regions of length d^(h−i) = B l, so l is even.
For every region starting at a and each offset 0 ≤ q < l use
one packet with its B chunks at coordinates

    r = a + q + j l,    j = 0,…,B−1.

Write X(i,r) for its chunk of m labels. Put the true weights in
(r,r+1/8), all distinct. Give a first chunk time −2 and each
other chunk time r−l+1/4, just after the previous chunk. We can
equally use the preceding chunk maximum plus an infinitesimal,
since only the indicated gaps matter.

For every nonfirst chunk Y = X(i,r) require all labels in X(j,u)
to precede all labels in Y whenever

    j ≤ i,     r−l < u < r.                                   (2)

These arcs respect true order. They respect t too, since the step
at j is at least l. Thus propagating the markers along P changes
no clock. There are hN chunks. With m ≥ hN the rectangles in (2)
need only O(mhN) comparisons in total to certify. Find the minimum
and maximum of every chunk and compare the relevant extrema. Take
the generated order including those internal extrema comparisons.

Give each X label a private parallel mate in a separate Z chunk,
with weights in (r−1/4,r−1/8). Group Z chunks in packets exactly
as for X. Within each Z chunk find the minimum and use it as a
marker for the entire chunk. No P arcs between X and Z are needed.
Every X is a proxy winner and every Z a true winner. Both bases
are perfect packet prefixes in their respective orders. There are
O(n/m) markers and n = 2mhN. If desired take m = Θ(L) for the
[linear comparison proxy](BLOCK_CELLS.md), L = ceil(H log₂(2H)),
H = 1 + log* n. For each h choose an arbitrarily large ambient
size and repeat disjoint copies, rounding down to a multiple of
2hN times the intended m. This changes log* by at most a constant
and allows m ≥ hN. Use disjoint weight ranges and translate all
clocks accordingly.

## A paid pair leaves an empty child

Call a coordinate used at level i if at least one target in its
X chunk is paid. Call a region active if it has a used coordinate.
In each active region choose one paying pair. The donor Y must
be in a strictly later chunk of that packet, so (2) applies.
No coordinate u strictly between r−l and r can have been used at
any level j ≤ i. Otherwise a restored target there has time above
t(Y) and is required to precede Y.

The open gap contains a full child region of length l/2. Indeed
the first multiple of l/2 strictly after r−l starts such a child.
At the last level children are individual coordinates. Mark one
such child forbidden. Each coordinate used for the first time at
level b avoids the forbidden child at **every** active region on
its path from b onwards, including levels where it has no target.

## Counting repeated uses

For any fixed starting level b, the number of coordinates avoiding
the forbidden children from b onwards and encountering at least
k active regions there is at most

    N ((d−1)/d)^k.

Induct on remaining height inside each region. At an inactive
region sum over all d children with the same k. At an active one
sum over at most d−1 children with k reduced by one, floored at
zero. This is a counting argument on a fixed tree, even though
the marks were chosen after inspecting the whole order.

A coordinate used more than k times has such a path from its first
use. Union over h possible first levels. With k = ceil(2d ln h)
there are at most N/h such coordinates. Give them h uses each
and all others k. Each use pays at most m labels. Dividing by
mhN proves (1).

## What bypasses the obstruction?

Keep X in true order. For even B put the Z mates of the first
half of every packet before all X, and those of the second half
after all X, respecting the internal Z orders. This extends P.
Every X packet now has a losing half followed by a winning half.
Even the best cutoffs make at least n/4 mistakes on X alone.
The freedom to move **competitors** matters. The example leaves
open a general argument charging Hamming error in other extensions,
and does not contradict the [single-guard bound](BLOCK_GUARD.md)
which samples extra anchors to bound the number of recent
predecessors. The clocks here omit that extra step.

[Lean](../../LinearMatroid/BlockObstruction.lean) proves the clock
clash, aligned hole, path-count inequality and final budget step.
The reduction from the matroid and the union over first levels are
written proofs. The [checker](../../scripts/check_block_obstruction.py)
checks the grid geometry and survivor tails on seeded restorations.
