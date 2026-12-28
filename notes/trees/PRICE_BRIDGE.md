# Local prices without locally sorted weights

[Hidden landmarks](LANDMARKS.md) give one linear comparison pass for
all distance scales. Outside one small exceptional set, unresolved
interval quota exchanges have short paths in the closure time tree,
even if they span many slots.

[Local peeling](LOCAL_PEEL.md) could handle an interval when many
labels were already in monotone order. Here **only their prices have
to be monotone**. The weights can oscillate arbitrarily around those
prices. In particular this handles the scrambled nested example at
the end of that note, even its randomised version.

## A simultaneous comparison theorem

Fix a public array of n labels and 0 < ε ≤ 1/2. Use strict weight
ranks w starting at one with public tie breaking. Deterministic

    O(n log₂(2/ε))

weight comparisons give the following guarantee on **every** compatible
order. For every nonempty layout interval I there is a known sorted
chain C(I), possibly using nearby labels outside I. Select any subset
of I and assign its members arbitrary integer gap prices p in [0,n],
monotone in either direction in layout order. Except for at most ε|I|
of these labels the following holds.

* If w(x) ≤ p(x), some c in C(I) satisfies x ≤ c by the transcript
  and w(c) ≤ p(x).
* If w(x) > p(x), some c in C(I) satisfies c ≤ x by the transcript
  and w(c) > p(x).

The chain is independent of the subset, prices and completion.
The witnesses and exceptions can depend on them all. There is no
need to discover which side a label lies on. The comparison algorithm
is independent of the matroid. As throughout, all unweighted work
is free.

Thus we may take k monotone lists in I, allowing different directions
and interleaving. Outside kε|I| exceptional occurrences we certify
**every** comparison x < y with

    w(x) ≤ p(x) ≤ p(y) < w(y).

Indeed the low and high witnesses are in the same sorted chain and
in that strict order. For example one can think of an arbitrary
sequence of purchase offers and sales with a monotone separating
price, even if the actual offer amounts are completely scrambled.

## 1. A quantitative chain join

We need the following parameter choice in [chain joins](CHAIN_JOIN.md).
On a padded binary layout of size M, for 0 < η ≤ 1/2 spend
O(M log(2/η)) comparisons. In **each aligned dyadic subtree** of
size m every increasing subsequence becomes a certified chain on
deleting at most ηm members. This is local to that subtree. We
do not require all those chains to be sorted together.

At height a use t=a² and L=⌈η 2ᵃ/(16a²)⌉. Sort outright through
height A = ⌈K log₂(2/η)⌉ for a large absolute K. Above that, at most
16a²/η chains are peeled at one join. The hidden list switches
children at most once, so the loss summed over the subtree is bounded
by

    m Σ_{a>A} (η/(8a²) + 16a⁴/(η 2ᵃ)) ≤ ηm.

Per input position, merging the endpoint lists costs in total

    O(Σ_{a>A} (1/a² + a²/(η 2ᵃ)) log₂(2a/η)) = O(log₂(2/η)).

For both estimates take K large enough that a⁴ ≤ 2^(a/2) above A
and the geometric tail starting there is at most η²/64. Base sorting
costs O(MA). Empty positions count in the bounds and need no comparisons.

## 2. Where a price is crossed

Pad the original array to a power of two N < 2n. For n ≤ 1 the
claim is immediate. We give the low-side construction. Repeat with
reversed weights and transformed prices n−p for the high side.
Take an integer H = ⌈log₂(1024/ε)⌉. Use the static upper packs of
[interval releases](RANGE_RELEASE.md#static-packs), changing capacities to

    q_h = 2^floor(max(0,h−H)/2).

Each leaf is a singleton or empty. At each node merge the child packs
in increasing order of their maxima, concatenating consecutive packs
greedily to capacity q_h. The resulting pack representative is the last
child maximum, and it certifiably dominates every member. Two consecutive
output packs together exceed capacity. Thus a node of height h has at
most 2·2ʰ/q_h + 1 packs. Merging costs O(N Σ_h 1/q_h) = O(N(H+1)).
Representatives of a given label can only increase going up.

For I of size m let S be the least power of two at least m, and write
S = 2ᵃ. The interval meets at most two adjacent S-cells. For a low
client x follow its representatives upwards. If it first exceeds p(x)
at a height h **strictly below a**, use its child representative c as
the bridge. If there is no such crossing, use its representative at
height a−1. For a=0 use the label itself. Every bridge is in the
client's S-cell. Only the analysis chooses these bridges.

At any fixed crossing height h, visit h-nodes from left to right for
nondecreasing prices, from right to left for nonincreasing prices.
Within each node list **all child representatives** in increasing
weight order. The bridges form an increasing subsequence of this
catalogue after losing at most q_h clients per node.

Indeed let u be the highest price on the chosen low clients in
previous nodes, or zero. Discard the clients in the single output
pack, if any, whose first child maximum is ≤ u and last is > u.
Every crossing pack ends strictly above its client's price, at least
u. Therefore all surviving bridges exceed u. Every earlier bridge
is at most u. Within a node we merely select distinct representatives
in their sorted order, without preserving client order. Each selected
representative serves at most q_{h−1} clients. There is no crossing
when q_h = 1.

## 3. Prepare the catalogues

For h > H put j=h−H and η_j=ε/(4096(j+1)²). At each h-node reserve
8·2ʰ/q_{h−1} consecutive catalogue slots, a power of two sufficient
for its two children's packs. Leave surplus slots empty. Apply
section 1 at tolerance η_j to this height's catalogue in each
direction, always retaining increasing weight order **within** nodes.
Repeat for the opposite weight polarity. The total comparison cost is

    O(N Σ_{j≥1} log₂(2/η_j)/q_{H+j−1}) = O(N log₂(2/ε)).

For S=2ᵃ and h<a, one S-cell corresponds to a whole aligned subtree
of 8S/q_{h−1} slots. In that cell the surviving bridges from section 2
lose at most 8η_j S clients in becoming a chain, by multiplying the
omitted representative count by q_{h−1}. These hidden chains are
certified within their separate catalogues. We still need to combine
them without identifying them.

## 4. Merge sparse lists into dense ones

Treat equal underlying labels in different occurrences as distinct
copies with a public tie break. In particular any inequality between
copies projects to a weak inequality of labels. Use ordinary physical
cells in the array. Process S = N, N/2, ..., 2. At a scale S=2ᵃ
keep active only previously inserted occurrences with h ≤ a.
Each occurrence belongs to its h-node and therefore to a unique
S-cell. We maintain that active occurrences in any two neighbouring
cells are sorted together. This survives subdivision, since neighbouring
new cells lie within one or two neighbouring old cells.

In each S-cell, for each catalogue with h<a, peel certified chains
of yet uninserted occurrences there until the residual height is
less than

    ceil(η_j S/q_{h−1}).

Insert each peeled chain. Use the known catalogue order relations
from section 3 for peeling. Previously inserted occurrences at h
remain active through this scale. Thus fewer than η_j S/q_{h−1}
members of any such certified chain are still absent, costing at
most η_j S additional clients.

At h=a insert all still absent child representatives in this cell
as one sorted list per catalogue, using the node's original merge.
For heights a≤H where we built no catalogue, use temporary copies
of the entire cell in sorted order, valid just at this scale.
Those labels are sorted because all packs are singletons there.
Consequently the final bridges at height a−1 need no trimming.
For m=1 take the singleton directly.

On each insertion separately merge the new list with the old active
list in each of the at most three cells consisting of its own and
its two neighbours. This maintains the invariant. Each old list
contains O(S) occurrences, because the density per catalogue is
at most 8/q_{h−1}, summable over h>H. Temporary copies cost only
a constant factor. Use the elementary asymmetric merge bound

    O(f log₂(2+S/f))

for f fresh entries. For instance split the old list into chunks
of length ceil(S/f), merge the last keys of chunks with the fresh
list, then binary search inside the designated chunk for each fresh
key. The chunk count is O(f). This step is important when many
levels are present.

For a peeled chain f ≥ η_j S/q_{h−1}. Its cost per fresh occurrence
is O(j+log(2/ε)). Each occurrence is fresh at most once. For the
terminal insertion at a=h the same total bound follows by monotonicity
of f log₂(2+S/f), using f ≤ 8S/q_{h−1} even when only a few entries
are still absent. Summing over h and cells gives O(N log₂(2/ε)).
Temporary lists cost O(NH) over all scales.

Take C(I) to be the active chain in the one or two S-cells meeting
I, forgetting duplicate labels. Store the list as it was at that
scale. For each polarity the losses over those cells are at most

    2S Σ_{h>H} (q_h/2ʰ + 9η_{h−H}).

The geometric capacity sum is at most 3·2^(−H), and
Σ η_j ≤ ε/4096. Even doubling for both polarities and using S < 2m
leaves the total below εm. This proves the simultaneous theorem.

## 5. Disagreements and matroid optimisation

Take two orders consistent with the comparisons. Group any matching
of inverted pairs into layout intervals I_i, one interval per group
containing its endpoints. Within each group, suppose its endpoints
admit k_i monotone price lists such that each pair b,y in the first
order has w(b) ≤ p(b) ≤ p(y) < w(y). Then

    number of grouped pairs ≤ ε Σ_i k_i |I_i|.

Otherwise a whole pair survives, and the comparison theorem forbids
its reversal. Everything including the grouping may be chosen after
seeing both orders. Intervals can overlap. **No feasibility of the
swaps is required for this part.**

For instance take nested arcs, each joining a winner b to a loser y.
Suppose every inner winner is cheaper than every enclosing loser,
and each winner beats its own loser. Give both endpoints the maximum
rank of a winner on the same or any inner arc. The condition holds
and the prices are nondecreasing from inside out, so the left and
right endpoints need only two lists. The orientations may vary.
There is no bound on the depth of overlap of the weight intervals.

For a matroid given by upper quotas on intervals, any nested matching
of feasible exchanges at the optimum satisfies this condition. At a
rejection y a tight interval already held its full quota of cheaper
winners. Every exchangeable winner must be inside it, as are all
intervening positions. Thus it contains all inner winners and their
weights are below y. Use the quota orientation for interval jobs by
taking the dual and reversing priorities. For this class a
[noncrossing matching](UNCROSS.md) of feasible inverted pairs exists
between any two optima. In a noncrossing matching all arcs through
one cut are nested. The two-list bound handles all those arcs
simultaneously at the cost of their span.

More generally suppose on each minor we have a layout such that two
orders differing by more than n/96 winners always have at least αn
inverted pairs in a matching groupable as above with total bill at
most Bn. An initial comparison preparation can restrict the pairs of
orders considered. Taking ε < α/B rules out such disagreement. Use
the optimum of any completion and [exact repair](../repair/PREDICT.md). For
fixed α and B this gives expected linear comparisons on every input
if the preparation also costs expected linear comparisons. More
generally we pay O(n log₂(2+B/α)) beyond preparation for prediction.

This removes the local weight-order obstruction in [local peeling](LOCAL_PEEL.md).
That example uses jobs, so take the quota orientation or simply
reverse the two orders and orient each pair accordingly. It leaves
a spatial issue. Grouping a noncrossing matching by the first dyadic
cut separating the endpoints pays O(n log n) total span in general
by summing n per depth. [A laminar construction](PRICE_SPAN.md)
forces this full bill for every grouping in a fixed layout. This
argument does not improve the [iterated logarithm](RANGE_RELEASE.md)
for unrestricted interval jobs or settle arbitrary matroids.

## Verification

[Lean](../../LinearMatroid/PriceBridge.lean) checks the bridge choice,
boundary ordering, one-pack charge, comparison through a shared
chain, neighbour invariant and prefix maximum. The catalogue density,
multiscale cost and global transfer are written arguments.
[Finite checks](../../scripts/check_price_bridge.py) exhaust weights, capacities
and monotone prices through five labels and sample larger cases.
They test the boundary and multiplicity argument, not the full sweep.
