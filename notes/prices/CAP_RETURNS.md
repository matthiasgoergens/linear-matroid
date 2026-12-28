# One bill for a whole run of falling caps

In [cap windows](CAP_WINDOWS.md) a difficult contact needs many
successive record lows among earlier neighbours. There is a way to
skip an arbitrarily long run of these. Between the lows the sequence
must keep **returning to the original offer**. This works for arbitrary
matroids and any processing order.

## Guarantee

Use the [deterministic forecast preparation](FORECAST_CHAIN.md).
Fix K,k ≥ 1 and 0 < ε ≤ 1. In

    O(n (log₂(K+2) + log₂(k+1)) / ε)

weight comparisons we get the following simultaneously for every
true fundamental exchange graph and every hindsight subset T of
omitted targets. As usual the exceptional set of ≤ εn labels can
depend on the graph and mask. Only comparisons count.

Work in either orientation, reflecting ranks if needed so the earlier
source s is cheaper than the later target t. For omitted labels use
their integer rank brackets [l,u]. Let z(s) be the first point at or
above the rank of s on the [source grid](GROUP_FORECAST.md#what-the-earlier-report-supplies),
including both endpoints. Outside the exceptions each uncertified
edge to t in T has both endpoints omitted. Either

* t's bracket is strictly interior to s's at both ends and has
  fewer than 1/K as many ranks, or
* t's bracket contains z(s), and **strictly between s and t in
  processing time** there are 2k adjacent targets of s in T

      a₁ < b₁ < a₂ < b₂ < … < aₖ < bₖ

  with

      u(aₖ) < … < u(a₁) < z(s) ≤ minᵢ u(bᵢ).

  Each aᵢ sets a strict record low among adjacent targets in T
  since s appeared.

For example, if the adjacent upper endpoints after each source are
nonincreasing, k=1 suffices to rule out the second alternative.
Arbitrarily many strict decreases are possible in this example.
The same conclusion holds for nondecreasing sequences with k=2.
No order of the upper endpoints has to be known ahead of time.

## Two scans in opposite directions

It suffices first to forecast contacts that are mutual, meaning
both true ranks lie in both brackets. For a mutual pair failing
the nesting test the later bracket contains an earlier grid point.
If it contains a point below the source rank, predict the greatest
such low offer among all visible neighbours. Every low offer is
below the target rank. Otherwise the high offer satisfies

    l(t) ≤ rank(s) ≤ z(s) ≤ u(t).

The decoder knows each visible grid and the split between low and
high points from previous reports, insertion ranks and one grid
index per source. It knows the graph and T from masks.

Start each source awake when it appears, with cap c=z(s).
At each later adjacent target in T, use the following update **after**
reading the report.

* If u < c, lower c to u and put the source to sleep.
* If u ≥ z(s), wake the source.
* Otherwise leave the state alone.

Ignore a source permanently once it has woken from sleep k times.
The cap always lies between the source rank and z(s), since each
adjacent target is dearer. A sleeping source can lower its cap
repeatedly without paying. A waking counts only on a change of state.

Before reading a high report the decoder is told which scan to use.

1. For an awake witness take all awake live adjacent caps in
   **descending** order. Send the number strictly above u. The next
   value is at least the witness cap and at most u. Every skipped
   source goes to sleep on this report.
2. For a sleeping witness take all sleeping live adjacent **original
   offers** in **ascending** order. Send the number at most u. Use
   the last of these. It is at least the witness offer and at most u.
   Every counted source wakes on this report, including the selected
   one.

Count sources with multiplicity and use public tie breaks. A target
can instead take the low prediction or abstain. All updates are
performed even on abstentions. Thus the counts in the two scans
together total at most 2kn per orientation. Each source falls asleep
at most k times before exhaustion and wakes at most k times. The
vector of counts, padded with zeros, costs at most

    ⌈log₂ binom(n+2kn,n)⌉ = O(n log₂(k+1))

bits by stars and bars. The decoder can read this vector up front.
It never needs to know which witness works. An exhausted source has
the claimed alternating sequence by taking each transition to sleep
and the next waking. The intervening further decreases only make
the next transition to sleep a stricter low.

Add the two orientation codes, target flags, ranks and grid indices.
Use the [causal tape bound](FORECAST_CHAIN.md#from-messages-to-marks)
to leave at most εn/3 marked targets. Mark every possible low
prediction and every high prediction with a live witness, choosing
one when several apply. In particular a mutual nonnested pair at
an unmarked target has z(s) in the later bracket and is exhausted.

Finally use the two searches of [cap windows](CAP_WINDOWS.md#combining-the-two-ends).
Handle chain endpoints by the chain search. On omitted endpoints take
the graph of nonnested edges into T failing the displayed second
alternative after removing marked targets. The graph has a linear
description for fixed K given the reports, ranks, grid splits, basis
and masks. No such edge is mutual. The zero-pass mutual sweep
therefore certifies all remaining directions outside another 2εn/3
labels. This step allows the conclusion about uncertified edges,
even though the forecasts were proved only for mutual ones.

## What is still possible?

The cap sequence with z=100 and adjacent upper endpoints
90,80,70,100,60,50,40,100 has six strict decreases and two wakings.
Alternating every decrease with 100 still gives arbitrarily many
wakings as the initial offer grows. Thus the argument alone gives
no constant bound. One can run the backward code of cap windows
alongside this decoder for an additional O(kn/ε) comparisons, forcing
k further strict records after t as well. Both requirements then
use the same reports and mask, with error budgets split between
the two decoders. The earlier records for the present theorem
start at s, whereas cap windows can also count targets before s.

[Lean](../../LinearMatroid/CapReturns.lean) proves the cap bounds, transition
bill, strict record lows alternating with returns, and the
live witness inequality. The scan encoding, composition
with the forecast preparation and comparison bound are written proofs.

[Grouping overlapping offers](CAP_PACKING.md) allows unbounded returns
and gives deterministic O(n log log n) preparation on every matroid.
