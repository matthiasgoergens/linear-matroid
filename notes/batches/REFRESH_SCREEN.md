# Round the same two pointers again in each minor

[Trimming packets](../packets/TRIM_PACKET.md) instead pays for known comparisons
inside the hidden intervals, with no bound on interval length.

The [interval screen](INTERVAL_SCREEN.md) converts two unsorted
pointers into a prediction. A rounding error in that prediction
need not haunt the whole repair tree. Rounding again on just the
live labels gives us a fresh error bound, even when the child
problem was chosen adaptively.

Write H = 1 + log* n, L = ceil(H log₂²(2H)), t = 2^L. Fix one
comparison transcript and one strict order extending it. Suppose
the labels can be partitioned into sets W each within a true
interval of at most t positions. Put δ = Σ_W σ(W)/n using the
[full simultaneous switch test](../lower-bounds/SWING.md) on the original problem.

**Theorem.** For any integer 2 ≤ d ≤ L satisfying δ ≤ 1/d²,
exact additional comparisons in expectation are at most

    O(n ( L(2t) + (L/d) 2^O(√log₂ d) )).

In particular δ = O(1/L) gives **n L^(1/2+o(1))**, improving the
single rounding exponent 2/3. At δ = O(1/L²) this gives
**n 2^O(√log₂ L)**. Both statements use just one scale. Structural
computation is free. No condition on any subsequent minor is needed.

## What persists

Sample once with probability 1/d using [packet thresholds](../packets/PACKET_THRESHOLD.md).
For d below L, charge O(n + nL/d) expected comparisons as in
[the first screen](INTERVAL_SCREEN.md#choose-the-sample-density).
Fix certified decisions in the original problem. Use sampled labels
as their own pointers and sentinels for missing bounds.

Condition on the resulting brackets. Write m for the number of
distinct endpoint keys and q for the number of remaining labels
with **neither** endpoint within t positions. We have

    E(m+q) = O(n/d + dnδ) = O(n/d).

A label in a later minor has the same weight. Its original two
bounds still hold, and even a deleted anchor can be compared as
an external key. We always count distances in the original order.
Thus the same absolute m and q work for every subproblem. We never
use a global membership decision as a claim about a different
minor. We make those fixings just once before starting repair.

## What changes

Choose an integer r ≥ 2 and k = 128r². In a call on N live labels,
**start again from the original two pointers**. Partition each
endpoint list restricted to this call into k chunks or fewer, taking
new endpoints by [rounding](BANDWIDTH.md#two-pointers-to-one-allowing-hidden-exceptions).
There are at most (1+2k)m endpoint keys, and at most

    q + 2N/k + 2m

brackets of width above 2t. The boundary chunk on a list may be
completely different from the parent's. Apply the interval screen
in this minor. Its basis prediction has symmetric difference

    e ≤ 4N/k + 4(m+q)

from the exact local answer. This holds pointwise on every call.

Rounding, screening and the subsequent filters cost in expectation
at most a constant times

    A N + W,   A = L(2t) + ceil(log₂(2k)),   W = k m L.

Indeed with u distinct new keys the graph term is
O(u log₂(2+N(2t+2)/u)) = O(u L + N) by splitting the logarithm.
The small bandwidth solves are included in A. Empty calls are free.

Run one [four-corner step](../repair/SQUARE_REPAIR.md#four-corners) at sample
rate p = 1/(4r) with this prediction. Solve each residual problem
recursively. No inherited mask is needed. The total expected volume
of the four children is at most

    2pN + 2e/p ≤ N/r + Z,     Z = 32r(m+q).

In particular the first term shrinks even if **all** the original
bad pointers survive into **each** child. Their cost goes into Z.

## Stop before duplication becomes expensive

At depth h solve every remaining call by [FLOOD](../general/FLOOD.md) at
rate L. In common units the conditional expected bill is at most

    (2A + L/r^h) n + 8^h ((2A+L) Z + W).                    (1)

Indeed level i has at most 4^i calls and expected volume at most
n/r^i + 4^i Z by induction. Sum the geometric terms for the
internal levels and add the terminal volume. The factor 8^h is
generous. This argument conditions on the exact corner inputs as
they become available. Correlations between levels do not matter.

Take h = ceil(√log₂ d) and r = 2^h. Then r^h ≥ d, k = 128·4^h
and A = O(L(2t)+h). Average (1) over the initial sample to get
the stated result. With δ = O(1/L) use d a sufficiently small
constant times √L rounded down, and with δ = O(1/L²) use a small
constant times L. In both cases L(2t) = O(L(L)) is absorbed.

The algorithm need not know δ. For example take d a power of two
and use budgets proportional to

    n (L(2t) + L · 32^ceil(√log₂ d) / d).

One can avoid any monotonicity issue by doubling a budget starting
at n and taking the smallest dyadic d ≤ L whose displayed cost fits,
with the general solver as fallback once the budget reaches nL.
Use fresh coins and a sufficiently large constant timeout multiplier.
Skip budgets with no eligible d. Once an adequate d fits, the
smallest fitting d satisfies δ ≤ 1/d² as well. This is why the
choice is made by density even if costs are nonmonotone.
Then Markov gives failure probability at most 1/4 from that budget
onwards. All completed answers are exact.

## Formal scope

[RefreshScreen.lean](../../LinearMatroid/RefreshScreen.lean) checks the
one-step contraction and (1) for a recursive bill with scaled integer
expectations. [IntervalScreen.lean](../../LinearMatroid/IntervalScreen.lean)
checks the coverage and transfer arguments used in each call. The
probabilistic and algorithmic reductions remain written proofs.
