# Refine both ends of an exchange with one shared forest

[Closing at a deadline](EXPIRY.md) gives a deterministic linear-comparison
split into ordinary minors sharing a slot per block, with at most εn
prediction errors for fixed ε. It uses the hidden exchange graph.

[Hindsight priorities](PRIORITY_RADIUS.md) also give shrinkage for any
measure chosen after the comparisons, at the same cost.

Start with a certified sorted chain and n other labels. Each has a
public interval of possible slots among the chain, numbered by the
count of cheaper chain labels. Use strict priorities. Fix a public
menu of at most 2^C directed graphs on those n labels. An entry is
true if each edge points from cheaper to dearer.

**Theorem.** Put H = 1 + log* n for n positive. For integers r,K ≥ 1
and 0 < ε ≤ 1, the following simultaneous refinement takes

    O(r ((n+C)/ε + n log₂(2rHK)))

deterministic comparisons. For each label v produce nested intervals
I₀(v) ⊇ … ⊇ Iᵣ(v) containing its actual slot. For every true graph,
outside some set of at most εn vertices, every edge still uncertified
satisfies the following in **both** directions, at every step j ≥ 1.
Write A = I_{j−1}(s), B = I_j(t) for either ordering s,t of its ends.

* B is contained in A.
* If B is not a singleton, both its endpoints are strictly interior
  to A and K|B| < |A|.

The initial intervals are I₀. Width counts integer slots, even for a
chain much larger than n. As in [bracket radius](BRACKET_RADIUS.md),
one may instead measure cells in any public coarsening that preserves
the input intervals, using the same cells throughout. Take C = n for
fundamental graphs using a basis mask. General directed graphs use
source and target copies of each label in the list code, breaking
ties publicly between copies.

For fixed accuracy and K, the worst-case cost goes from
O(n r² log log(n+2)) to O(n r log₂(2rH)) for matroids, with a
stronger inclusion guarantee. The local estimate of BRACKET_RADIUS
can still be better on short intervals.

## The public graph

Join every still incomparable pair satisfying the displayed conditions
in both directions at every step. This needs no graph advice. Along
any walk of length h ≤ r starting at v, the initial interval at the
far end contains Iᵣ(v). If the latter is nonsingleton, the far end
has initial width at least K^h |Iᵣ(v)|. For h positive the inequality
is strict. Apply the condition one step at a time, decreasing the
index, then use refinement. Singletons still give the common slot
property for the entire radius-r ball.

Thus the [public block reduction](BRACKET_RADIUS.md#using-the-graph-without-the-optimum)
applies unchanged. For example, two groups with disjoint initial
intervals across groups are at distance greater than 2r. Remove the
smallest of the first 2r positive distance layers from one group.
This costs ≤ n/(2r) vertices and separates the groups. Solve the
components as ordinary projections with the reference and exceptions
of that reduction. The prediction misses at most εn + n/(2r) winners.
Solving the projections can still be expensive. [Distance alone](INTERLEAVED_CUTS.md)
does not give a simultaneous separator for all disjoint pairs.

## One description across all rounds

Call an ordered incidence (s,t,j) bad if the condition on A,B fails.
Write p_v for the true slot. Call a bad incidence a hit if p_s ∈ B.
Such a B cannot be a singleton. We first bound the number of distinct
targets having a hit, **over all r rounds together**.

Suppose there are t₀ = ⌈εn/2⌉ such targets. Choose one witness per
target in hindsight. Send the graph index and use [forest lists](FOREST_LISTS.md)
on the union of the chosen edges, always oriented by the original
graph. Each selected occurrence needs its list depth and now also
its round. The number of endpoint occurrences, including repetitions,
is at most 2t₀. In detail, use the induced graph on the marked endpoints,
send the one hierarchy, then at each endpoint send a unary count of
its (depth, round) records and their values. Group by node and round,
removing duplicate occurrences. Mark which occurrences are targets.
Each chosen witness is covered in the list for its own round. There
is no need to send its partner.

At the start of a round the old intervals of **all** occurrences are
known. In each list use the nondecreasing running maximum of winner
slots as prices, with default zero. Here winners denote the source
copies of the original arrows. The price of either occurrence on a
covered edge is between its two true slots, inclusive.

For each old interval [a,b] put grid points at b and at a, a+w, …
up to b, with w = ⌈(b+1−a)/K⌉. At most K+1 points are used. A hit
gives an interval B containing a grid point from its witness source.
Indeed B meets [a,b] at p_s. If it misses both endpoints it must be
strictly inside. If it also misses the grid its length is at most
w−1, which implies K|B| < b+1−a, contradicting failure.

Merge the hidden list prices into the sorted union of all the list's
grids. For a list of length q this takes O(q log₂(K+2)) bits. For
instance encode the q nondecreasing counts of grid points at or below
the prices by a multiset index among at most binom((K+2)q,q) choices.
For each marked target predict the predecessor or successor grid point
at its price, with a bit to choose. The price belongs to B since B
contains both slots. At least one choice therefore lies in B.
This is a static merge within a round, even though earlier rounds
influence the next grids.

The total tape budget is

    D = C + O(n + t₀ log₂(2rHK)).

The tape is hidden. The decoder knows how long each merge message
is from the public past and the occurrence records. All predictions
for a round are available before that round's tests. Invalid tapes
can abstain. A pair of copies at the same label causes no problem
since only one occurrence is marked as a target there.

## Pay for the tape just once

Use [weighted marks](FORECAST_CHAIN.md) on cells of possible slots.
Start each tape of length at most D with unit mass. Process n batches
of r visits in total, in round-major order, so a batch here is any
successive r visits and may cross a round boundary. Freeze the mass W
at the start of each batch as a reference, updating actual tape
weights after every visit.

At a visit place marks by scanning cells in the label's current range.
Whenever accumulated prediction mass exceeds W/(r 2^b), mark that
cell and reset the counter. Discard predictions outside the range for
this visit. Locate the true cell among marks by binary search, reporting
a singleton on equality or the intervening run on a miss. This report
is the new interval. On a nonsingleton report multiply by 2^b each
tape predicting in it. The increase is at most W/r, so the total
mass stays at most 2W during the batch. There are fewer than 2r 2^b
marks per visit, costing O(b + log₂(2r)) comparisons. This remains
valid if the actual slot space is huge, since only marks are searched.

After n batches the mass is at most 2^(D+1+n). Choose
b = 1 + ⌊(D+1+n)/t₀⌋. The supposed tape would have t₀ boosts,
a contradiction. Hence each true graph has fewer than t₀ targets
to remove. This proves the claimed main comparison budget.

## Certify the remaining failures

For each graph and removal mask, consider all bad incidences outside
the mask across all rounds. For the true record none is a hit.
If s is cheaper than t, p_s must therefore lie strictly below the
lower endpoint of B. Forecast just the minimum such lower endpoint
for s. In the reverse case forecast the maximum upper endpoint, with
p_s strictly above. One chain comparison per direction at s would
prove every one of the corresponding inequalities by transitivity.
All forecasts are determined by the graph, mask and public intervals.
Run the [row lemma](CHAIN_PROBE.md#the-row-lemma) on this menu of
size ≤ 2^(C+n) for both directions, leaving at most εn/2 further
exceptional sources at cost O((n+C)/ε). Retain the original reported
intervals even if the final searches imply stronger bounds.

## Checks

[Lean](../../LinearMatroid/ForestRadius.lean) proves the interior and grid
width inequalities, the visit and batch charges, and growth along
walks. [The checker](../../scripts/check_forest_radius.py) tests 1,029,330 interval
predictions and 2,000 mass batches. The coding, composition of the
comparison searches and projection application are written arguments.
