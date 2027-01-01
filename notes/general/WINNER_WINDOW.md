# An exact batch with equal inclusion probabilities

[Arrival volume](../sampling/ARRIVAL_VOLUME.md) bounds full solves at lower rank by the number of bases.

How much does it cost to ask specifically for winners? Here is one
answer when we require exactness. It also gives a way to turn small
restrictions into approximate winner batches.

Let G be the minimum basis of a matroid on n labels with rank r,
using public tie breaks. Write R(s) for the worst optimal Las Vegas
comparison rate per label through size s. All structural work is free.

**Theorem.** For r ≥ n/2 and 1 ≤ s ≤ r we can report a set of
exactly s winners using

    O(n + s R(s))

expected comparisons on every order. Each winner has inclusion
probability s/r on that very order. The worst-case bound is tight
up to constants even at n = 2r. We only need to solve exact basis
problems of size at most s.

The reports can be strongly correlated. In fact they are a random
cyclic run in the greedy order of G. We output an unordered set.
For s = r this still leaves the original problem. For
s ≤ n / (H log(2H)), H = 1 + log* n, the
[known upper bound here](FUTURE_TREES.md) makes the cost linear.

## Choosing a run without sorting

Number the accepted labels 0 through r−1 in cheap-first order. Pick
a uniform start and take s consecutive numbers modulo r. Each number
occurs for exactly s starts. A weight interval contains a consecutive
range of these numbers, possibly empty. We can compute the range
from the ranks of the two prefixes ending just before and just after
the interval.

Use the conceptual tree which splits every weight interval of more
than s labels into equal halves up to rounding. Visit only nodes whose
range intersects the run. At a visited internal node find the split
by linear median selection, then query ranks to decide which children
to visit. Maintain the full set of cheaper labels, including those
in skipped subtrees. At a visited leaf contract this set and solve
the restriction to the leaf. The answer gives the right winners by
the greedy predecessor test. If only part of their range is requested,
use at most two linear selections among these winners to trim the
answer. Sorting that answer would spoil the bound.

**Cost.** Fix the order before drawing the start. At each depth the
nonempty ranges are disjoint. At most two nodes have some but not
all of their winners requested, since the run has at most two cuts
on the circle. These nodes cost O(n) in total for splitting, by
geometric decay of the largest size. Each nonempty node has probability
at most s/r of being fully requested, by considering just its first
winner. Thus fully requested nodes cost in expectation at most

    O((ns/r) ceil(log₂(n/s))) = O(n)

for splitting, using r ≥ n/2 and log₂ x = O(x). This argument
continues splitting even a fully requested interval if it has too
many labels. One winner can be surrounded by arbitrarily many losers.

At the leaves the fully requested expected volume is at most ns/r.
At most two leaves are partially requested, even across depths
because leaves have disjoint ranges. The total expected leaf work
is at most (ns/r + 2s)(R(s) + O(1)). For smaller rank the same
algorithm retains these unsimplified estimates.

## Why both charges are needed

On the uniform matroid of rank n/2, even a single exact winner must
have at least n/2 provably dearer labels. Otherwise a linear extension
can place it after all labels except its known successors, making it
lose. Its comparison component therefore needs at least n/2 edges.
The argument holds almost surely for Las Vegas algorithms since
there are only finitely many inputs.

For the second charge one can use the [first batch lower bound](FIRST_BATCH.md#a-lower-bound-from-the-local-record)
with a small adjustment to fix the rank. For sufficiently large s take
its record of size b ≤ floor(s/8). Pair it with an independent copy
on the dual matroid in reversed order. Each pair has size 2b and rank
b. Pack as many pairs as possible, then fill the even remainder with
equal numbers of loops and coloops. Use public order between summands.
A report on a dual copy is a reversed membership guess on the original,
so exactly the same local inequality applies. Even without equal
marginals at least 3s/4 reports fall in copies. Summing the inequalities
with zero errors costs Ω(s R(s)) in expectation. For bounded s the
uniform example suffices. This part uses the written local record
reduction. Both lower bounds apply even if the algorithm can choose
the distribution of its exact s winners freely.

## When can a smaller restriction suffice?

Choose a distribution on sets A of at most m labels and rank at
least max(s, |A|/2). Draw A and run the algorithm on the restriction.
For any fixed global order the expected number of false winners is
**exactly**

    s E_A [1 − |G ∩ A| / r(A)].

Indeed every global winner in A survives restriction, and each of
the remaining local winners has the same probability of being reported.
The comparison cost is O(m + s R(s)). Under a known prior replace
|G ∩ A| by the sum of the membership marginals in A. This gives a
one-sided test at any desired scale using just the prior and ranks.

For a guarantee on every order the best such distribution has error
fraction

    1 − min_{p in the base polytope} max_A p(A)/r(A).

This follows by finite minimax since every basis is realised by putting
it first, and mixtures of basis indicators give the base polytope.
The formula assumes at least one eligible restriction. For example,
on a ground set partitionable into two bases, a partition into eligible
sets with total rank at most (1+δ)n/2 works with error at most
δ/(1+δ) by choosing parts proportionally to rank. Conversely on
the uniform matroid of rank n/2 with m ≤ n/2, p identically 1/2
forces error at least 1/2 for this method. There the cheapest s in
a sufficiently large random sample work well. Finding a cheap
winner-only strategy covering the cases between these extremes
remains open. The [earlier batch algorithm](FIRST_BATCH.md) may
instead decide to report losers.

[Lean](../../LinearMatroid/WinnerWindow.lean) checks the interval
split arithmetic, a path cost inequality, the exact count of starts
covering each rank, and the restriction error identity. The algorithm,
expected tree cost, minimax and lower bound are written arguments.

[Traversal checks](../../scripts/check_winner_window.py) cover 9,305 windows on binary examples, Vámos orders and a long run of loops.

## Low rank via shared arrival records

For **any** positive rank r, the same cyclic sample takes expected

    O(n + (s/r) A(M) R(s))
      = O(n + s (1 + (ln b)/r) R(s))

comparisons, with b the number of bases and A the
[arrival volume](../sampling/ARRIVAL_VOLUME.md). In particular the
factor multiplying s R(s) is O(1 + ln(n/r)). This replaces the
unsimplified estimates above when winners are sparse.

First find the two endpoint winners of each nonwrapping piece.
To select one winner by its greedy index, split the labels by median
and query the rank of the cheap half in the current minor. Continue
on just one half, contracting the first and subtracting its rank from
the index if going right. The geometric sum is linear. With at most
four endpoints known, a linear scan identifies the price intervals
including their endpoints and the cheaper labels to contract.
Solve each interval by the arrival-volume algorithm. Its rank is
the number of requested winners in the piece, at most s. Return the
union. In particular no interior membership test or final sort is
needed.

**Sharing lemma.** For each start u let the resulting one or two
interval minors be N. Then

    Σᵤ Σ_{N at u} A(N) ≤ s A(M).

Fix one random arrival permutation and use its restriction in every
interval. A local record is a global record. Indeed all cheaper labels
outside the interval have been contracted, while the cheaper arrivals
inside are identical. A rank increase against this larger set of
competitors persists against the global set of cheaper arrivals.

Charge a local record to that same global label. For a winner it
occurs in at most s windows. A loser inside an interval has a preceding
winner inside the same interval, so charge its **coverage** to the
nearest preceding winner. That winner has just s possible starts.
A loser before the first winner is never covered. Thus each global
record is counted at most s times, even if many losers use the same
preceding winner for the coverage argument. Take expectations.
The linear overhead of the interval solves sums to O(n) on each run.
The lemma pays for the remaining work after averaging over starts.
Finally use b ≤ binom(n,r) ≤ (en/r)^r.

The same proof applies to any random collection of disjoint price
intervals with each label covered with probability at most p. The
expected sum of the arrival volumes is at most p A(M). Intervals
can depend on prices but must be independent of the auxiliary
arrival permutation used in the proof.

[Lean](../../LinearMatroid/WindowVolume.lean) checks record persistence
and the per-label count over starts given the covering winner.
