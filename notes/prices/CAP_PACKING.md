# Group overlapping offers before forecasting a rank

**Theorem.** For every matroid on n labels, every prescribed
processing order, K ≥ 1 an integer and 0 < ε ≤ 1, deterministic

    O(n (log₂(K+2) + log₂ log₂(n+2)) / ε)

weight comparisons give a certified chain and brackets for the
remaining labels. Outside an exceptional set of at most εn labels
every exchange at the minimum basis is certified or satisfies both
conditions below.

* Both endpoints are off the chain. The later bracket lies strictly
  inside the earlier bracket at both ends.
* The later bracket has fewer than 1/K times as many actual ranks.

In particular one can take K = ⌈log₂(n+2)⌉ at the same asymptotic
cost as K = 1. This is the [forecast chain guarantee](FORECAST_CHAIN.md)
for an **arbitrary** fundamental graph. It holds simultaneously for
every true direction graph in a public menu of size 2^C, for
O(C/ε) additional comparisons, with exceptions depending on the
entry. For matroids include the basis masks in the menu. Only
comparisons count and the computation can be exponential.

[Returns](CAP_RETURNS.md) allowed a linear bill for bounded
alternation. We now allow arbitrarily many returns. For the new
bound it suffices to count rejections of *disjoint* offers.

## A choice of safe guesses for each source

Work in one time orientation, reflecting ranks and reversing
directions if necessary so that an earlier source s is cheaper
than its later target t. Write p(s) for the rank of s. Use the
[grid on each earlier bracket](GROUP_FORECAST.md#what-the-earlier-report-supplies).
As there, a mutual pair failing the conclusion has a grid point
in the later interval [l,u]. Here mutual means both ranks belong
to both intervals. When the point is below p(s), predict the
greatest low point on any visible neighbour. It lies between
the witness and the target rank.

Otherwise the least grid point z(s) at or above p(s) satisfies

    l ≤ p(s) ≤ z(s) ≤ u.

Maintain the cap c(s), initially z(s), by taking its minimum with
each subsequent adjacent omitted target's upper endpoint after the
report. It remains at least p(s). Therefore **every** integer in
[c(s),z(s)] works for this witness.

Before the target's report form these windows for all visible
neighbours. Pick the largest remaining left endpoint, keep the
window supplying it and remove all windows containing that point.
Repeat until empty, breaking ties publicly. The chosen points
hit all windows. The kept windows are disjoint in descending order,
since a surviving right endpoint must be strictly below the point
just picked.

For a high prediction send the number of chosen points strictly
above u. The next point is at least the point hitting the witness
window and at most u. Thus it predicts the report. The decoder
knows all windows and uses only the count, without knowing l or u.
Call each skipped window a rejection at t. Use just one prediction
per target and charge only the actual scan. All caps update after
the report even when there was no scan.

## The counting argument

Take a balanced binary tree with the ranks 1 through n as leaves
in order. At each internal node let v be the first rank in its
right child. A rejection has

    u(t) < c(s) ≤ z(s).

At the lowest common ancestor of u(t) and z(s) we have
u(t) < v ≤ z(s). Charge one of two accounts.

* If v ≤ c(s), charge s at that node. Its next cap is at most
  u(t) < v and can never rise again.
* If c(s) < v, charge t at that node. Its rejected window contains
  v. No other rejected window at t contains v.

Each label has at most ⌈log₂ n⌉ ancestors on the appropriate path.
Consequently the total count per orientation is at most
n ⌈log₂ n⌉. Encode the n nonnegative counts, padding with zeros, by
their index among vectors with at most this sum. Stars and bars costs

    ⌈log₂ binom(n + n ⌈log₂ n⌉, n)⌉ = O(n log₂ log₂(n+2)) bits.

**Local version.** For just the actual rejections, give each source
and target a private list of cut values. Require that each rejected
pair shares some value u(t) < v ≤ z(s) on its two lists. The same
argument bounds the rejection count by the total list length B.
These lists are never transmitted or consulted. They can be chosen
in hindsight and an upper bound B gives cost O(n log₂(2+B/n)) bits.
For example, if a single cut separates all rejected endpoint pairs
in a component, one entry per vertex there suffices. Fractional
lists work too. Assign each pair a unit distribution on eligible
cuts. At each vertex pay the sum over cuts of the maximum incident
probability there. For each vertex and cut at most one incident
pair could charge there, so taking expectations proves the bound.

## Turning counts into comparisons

Include the two orientation codes, basis or graph, insertion ranks,
grid splits and prediction flags in the [causal decoder](FORECAST_CHAIN.md#from-messages-to-marks).
No information about future reports is used except through this
bounded tape. Mark every target having a mutual nonnested contact.
By the tape bound these targets number at most εn/3 with the stated
budget, using absolute ranks for grid points even during adaptive
insertions. The remaining two searches there settle chain contacts
and all off-chain nonnested contacts outside at most 2εn/3 more
exceptions. Indeed the latter graph after deleting the marks has
no mutual edges, and can be specified by the entry, masks, insertion
shape and known reports. This proves the theorem.

For the local version with a smaller budget, include only count
vectors within budget. The conclusion applies to each entry admitting
such a scan on the resulting reports. It is enough to meet the
budget for one choice of predictions covering the required targets.

## A sharp example for this scan

Consider the abstract high requests, with N = 3^h. Give source j
original offer j, for 1 ≤ j ≤ N. Process targets i from N down
to 1, with upper endpoint i. Target i sees its private witness
of offer i, used just once, and the sources

    j = i + 3^a ≤ N,    a = 0,1,2,…

All sources are visible before the first target. The private
window is [i,i]. At a=0 the other window is [i+1,i+1]. At a≥1
the most recent earlier request for j was j−3^(a−1), giving

    [i+2·3^(a−1), i+3^a].

These windows are pairwise disjoint. Hence every one except the
private witness is rejected. On the first half of the integer
range i ≤ N/2 there are Θ(log N) rejections each. This gives
Θ(N log N) rejections and Θ(N log log N) bits for the specified
fixed-length stars-and-bars code. The example can use actual
distinct ranks by adding a common offset to the offers and upper
endpoints and putting all sources then targets below the offset,
with lower endpoints one and extra unused ranks above. All
directions then hold.

This is a lower bound on that scan's accounting. An ascending scan
finds the witness immediately and the reports here move monotonically.
It is no lower bound on preparation or optimisation. The theorem
also leaves the strictly nested exchanges unresolved.

[Lean](../../LinearMatroid/CapPacking.lean) verifies the disjoint greedy
cover, injective charging and balanced tree cut lists. The descending
prediction uses [RecordCaps.scan](../../LinearMatroid/RecordCaps.lean).
The tape length, example and algorithmic composition
are written arguments.

[Refining both endpoints](BRACKET_RADIUS.md) gives a public graph
whose radius-r balls share an original slot, with cost depending on
local interval sizes.

[One forest for truthful lists](FOREST_LISTS.md) gives the matching
worst-case menu bound at linear volume and reduces the deterministic
nesting cost to O(n log₂(2+log* n)) at fixed accuracy.
