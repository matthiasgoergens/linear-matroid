# A smaller budget for simultaneous tree comparisons

[Simultaneous packs](SIMULTANEOUS_PACKS.md) prepare a tree for hidden
comparison requests in O(n log(2+k/δ)) comparisons, sharp for this
guarantee. [Approximate circuit ranks](NEAR_CIRCUITS.md) use this
to allow extra rank in overlapping groups.

This answers the implementation question about [tree prices](TREE_PRICES.md)
in Claude's branch. Keep the path decomposition and forecast-slot proof.
For 0 < δ ≤ 1 we can use **O(n/δ)** comparisons. In particular we can
start rounding at size O(1/δ). The old prescription starts at order
1/δ² with a large multiplier.

## Shift the capacities

Let L ≥ 2 be a power of two. Use singleton packs below L. Above that
use band j ≥ 1 and capacity q as follows,

    L 4^(j−1) ≤ s < L 4^j,     q = 2^j.

At a straddling upper pack discard only labels at or below the cut.
At least the high representative is spared. The induction needs only
surviving winners, which are on the discarded side. Symmetrically at
a lower pack discard only labels above the cut. Thus the combined
charge per merge is at most 2(q−1).

At one binary scale [a,2a) each leaf participates in at most **four**
merges. Within one smallest-first run the first merge of size s in
this scale leaves all other groups of size ≥ s/2, so two more merges
on this leaf would reach 2s. There are at most two relevant runs,
one ending at that scale and one leaving it. Thus the number of
merges in band j is at most 6n/(L 4^(j−1)), adding the bounds at
the two binary scales. Total charge is at most

    (12n/L) Σ_{j≥1} (2^j−1)/4^(j−1) = 32n/L.

Retain each partition sorted by representative. The representatives
selected from consecutive packs stay sorted, so merge two sorted
lists in each direction. Below L the bill is O(n log L) by the
binary-scale bound. In band j each child contributes O(L 2^j) keys
per direction by its own pack bound, including smaller bands. Hence
the remaining bill is O(n).

## Shift the search budgets too

Skip the forecast procedure on paths with top size below L. Their
pairs are already compared by the sorted singleton summaries at the
path output. On larger paths put **all** input groups smaller than L
in one band zero, q=1. Each leaf is in such a group at most once.

Across these paths band zero supplies at most n keys. Band j ≥ 1
supplies at most 10n/q. Indeed each input of size s supplies at most
4s/q+2 ≤ 5s/q since s ≥ 2q
when L ≥ 4. Take L ≥ 4 henceforth. Each leaf visits at most two
such inputs per band. Thus the summed restart prefix lengths M in
each band are at most 20n/q, including band zero.

Use B = K(j+1)² as before. Each band charges at most
12q ΣM/B ≤ 240n/B boosted endpoints. Hence at most 480n/K in all.
The chain comparison bill is at most

    2Kn (1 + 10 Σ_{j≥1} (j+1)²/2^j) = 222Kn.

Indeed fewer than 2^B marked slots take at most B probes by balanced
binary search, each at most two comparisons. On a miss the finite
bracketing marks have already been probed. Use any public order
within a band, including attachment order with upper keys first.

Taking L ≥ 64/δ and K ≥ 960/δ, rounded up to a power of two and
an integer respectively, proves the claim. K is independent of
the number of small scales.

## What to test on finite instances

If the path has at most 2^B−1 keys at a restart, simply insert the
current keys exactly by binary search. Update the chain, skip all
forecast records for this band, and restart normally at the next.
This has zero miss charge and uses at most B comparisons per key.
In particular at n = 10,000 we can use K=14 on **all** bands.
With no misses L=4096 already suffices for δ=1/96, so merges of
size 4096 and up can round with a binding numerical guarantee.
This finite shortcut uses exact chain insertion. It does not test
the exponential records.

For a particular tree one can budget more tightly still. Before
comparing anything, compute the sum of 2(q−1) over the actual
auxiliary merge sizes, omitting the root path output when its
summary is unused and all desired pairs there use chain comparisons.
Choose any capacity schedule meeting the desired bill, retaining
monotone capacities. For an asymptotic comparison guarantee also
keep the stated schedule outside the finite test range.

Run `python3 -B scripts/check_tree_prices.py`. In addition to the original
600 cases it checks 600 shifted instances for merge counts by binary
scale, discarded sides, pair inequalities and the global rounding
budget. It exercises neither forecast search nor the full optimiser.
