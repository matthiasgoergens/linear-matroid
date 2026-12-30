# Two orders and a hidden partition

[The rank defect test](GRID_DEFECT.md) permits approximate boundaries, even layouts with no filled interior prefix.

The [offline test](OFFLINE_SURVIVAL.md) allows full hindsight on
logarithmically many draws. Here **two draws suffice** under an extra
condition on the gaps in one of them. One draw supplies a layout.
The other plays the role of the actual prices. The algorithm never
learns the compatible cuts, even approximately.

## What to look for

Fix δ in (0,1/5] and success probability ρ in (0,1]. Choose p = 2^(-l)
with l a positive integer large enough that 2p(l+1) ≤ ρδ/8.
Put ε = pδ/16. On n labels of rank at least n/5, compare actual
prices at expected cost O(n) under a given prior. Given the transcript
including coins, draw two independent posterior orders.

Seek a single basis filling the following prefixes simultaneously.

* On the second order, prefixes at δn or more distinct positive ranks.
* On the first order, the boundaries of a partition into intervals.
  For a fixed constant h ≥ 1, intervals of length greater than h
  must have **total basis diameter at most εn**.

Include the empty and full prefixes. An interval's matroid is obtained
by contracting all earlier labels and restricting to the interval.
Its diameter is the maximum of |B−C| over two of its bases. It is at
most the smaller of its rank and corank. A long interval consisting
of loops and coloops costs nothing. Even a single huge rank-one
interval costs at most one. The cuts, basis and gaps can depend on
both entire orders.

**Criterion.** Universal expected linear comparisons are equivalent
to attaining probability at least ρ for every such prior with uniform
constants h and comparison budget. An exact solver works with h = 1.
For sufficiency, the first order can even be any public layout chosen
using the transcript and fresh coins, provided the second order is
drawn independently from the posterior given that information.

## Recovering a useful basis

Write π for the layout and use the actual order as the second draw.
This has exactly the required joint law. For a grid of cuts in π,
compute the cheapest basis filling all grid cuts. This just sorts
each grid interval by actual price and runs greedy in concatenation
order. The slices are independent because their earlier bases span
all previous labels.

Here are two facts about this operation.

1. Removing or inserting one cut in an interval changes at most the
   size of its smaller side in exchanges. In the interval minor,
   moving the left side first preserves all old left winners and can
   only lose old right winners. The number of exchanges is the
   increase on the left. Other intervals are unchanged.
2. If the imposed cuts are a subset of the hidden boundaries, the
   result fills all the promised actual prefixes. Indeed the common
   witness is feasible in the direct sum of slices. Price greedy in
   this sum takes at least as many from every actual prefix as that
   witness. The ambient rank forbids taking more on the filled ones.

Take K ≥ 6/ε an integer. Choose L uniformly from the K lengths
2h, 4h, …, 2^K h (take h integral), and put a cut every L labels
with uniform random offset modulo L. Keep both endpoints. Compute
the grid basis A using O(n log(2L)) comparisons, linear for fixed
parameters.

On success fix the hidden boundaries **before** the grid coins.
We compare A to a basis Z obtained with a subset of those boundaries.
The following edits are solely for analysis.

* First insert both ends of each gap of length g ≥ L. Each insertion
  costs at most L by fact 1. Erase the grid cuts strictly inside each
  such gap as a batch. Both local answers are bases of its interval
  minor, so this costs at most its diameter regardless of the number
  of erased cuts.
* In each shorter gap containing a strictly interior grid cut, insert
  the left endpoint if absent, then erase the interior cut. Each
  edit costs at most g because the two positions are at most g apart.
  The chance of such a cut is at most g/L.

Keep original grid cuts that were hidden boundaries. The resulting
cuts are all hidden, so fact 2 applies to Z. The extra expected
boundary charge per gap at fixed L is at most

    f(g,L) = 2L if L ≤ g,  and 2g²/L otherwise.

Summed over doubling lengths this is at most 6g by two geometric
series. All charged diameters are from gaps longer than h. Thus

    E |A−Z| ≤ εn + 6n/K ≤ 2εn.

In particular for N the slices of the promised actual prefixes,
D = r − r_N(A) ≤ |A−Z| since A ∩ Z is N-independent. This is one
bound for the entire chain, without summing deficits over prefixes.

## Paying for the unknown success event

Suppose linearity fails and use the [paid hard priors](PAID_BOX.md).
On these priors any exact partial report of q bits with c comparisons
and requests totalling Q labels satisfies

    d E q ≤ E c / R + 1.1 d E Q,

where d > 0 is fixed and R tends to infinity. Apply the
[record projection](FACE_SURVIVAL.md#why-a-cheap-experiment-cannot-pass-on-hard-priors)
to A at release rate p on **every** trial. It only uses A and actual
comparisons and requests. Conditional on a successful pair, averaging
over the grid and projection coins gives

    E q ≥ δn − (1+1/p) 2εn ≥ 3δn/4.

Failure contributes nonnegative reports. The unconditional expected
request size is at most 2p(l+1)n ≤ ρδn/8 and expected ordinary
comparisons are O(n). This contradicts the paid inequality for large
R. The dependence of p on ρ pays for running even on failures.

## Remaining obstacle

For example the condition holds with bounded layout gaps, even when
the actual order has one enormous gap and all its useful ranks are
clustered together. The layout need not have a prescribed number of
filled ranks. In contrast, merely asking for δn distinct ranks on
each side permits a long layout gap with linear rank and corank.
The proof pays its full diameter. Removing this charge would give the
unrestricted two-draw criterion.

[Lean](../../LinearMatroid/HiddenGrid.lean) checks the telescoping
bound on the sum of the boundary fees over arbitrary lists of gap
lengths and doubling scales. The matroid and probability reductions
are written arguments. The [checker](../../scripts/check_hidden_grid.py)
enumerates all hidden partitions and offsets at four scales on seeded
binary and Vámos layouts and checks compatibility for every witness.
