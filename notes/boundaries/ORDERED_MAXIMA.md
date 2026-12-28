# Sorted set maxima with few private witnesses

Given m labels in unknown strict weight order and an arbitrary public
family of sets of labels, find each nonempty set's maximum **and sort
the distinct answers**. Count weight comparisons only. There may be
exponentially many sets.

Let k be the largest size of a subset B such that every x in B has
a private witness, a set meeting B in exactly x. Equivalently this
is the maximum induced matching size of the bipartite incidence graph.

**Theorem.** There is a Las Vegas algorithm taking expected
O(m log₂(2+k)) comparisons on every input. It needs neither k nor a
decomposition of the family. This order of growth is tight in the
worst case for each positive k. The same algorithm gives minima by
reversal.

The application below replaces triangular width by induced matching
size in the [delayed solve bound](RANGE_BILL.md). The proof adapts
[short insertion searches](../prices/SWING_INSERT.md). Here old records can
be discarded, and the analysis can condition directly on the set
of labels already presented.

## One threshold per arrival

Present the labels in a uniformly random permutation. For every set
store its maximum so far, using a common bottom sentinel for empty
sets. Maintain the distinct real maxima in one sorted list.

On arrival of x ignore it if it belongs to no set. Otherwise take
h to be the **least** old maximum among sets containing x. Its
identity is available from the list without comparisons.

* If x is below h, nothing changes.
* Otherwise x becomes a maximum. Find its place by doubling the
  search distance upwards from h, then bisecting. Update exactly
  those incident sets whose old maxima precede x. Erase records
  no longer serving any set.

Thus the only search costs O(1 + log₂(1+J)), where J is the number
of old records strictly between h and x. Put J = 0 on a skip.
All stores and deletions depend only on the revealed order. The
algorithm never sorts the nonrecords.

## Why a long jump requires a private set

Fix the unordered first j arrivals V, including the next label x
to be processed. Conditional on V, x is uniform in V. The state on
V minus x is determined by that set alone.

Partition V in true weight order into blocks of t labels with a
possibly short last block. If J ≥ t, at least one skipped record
is **below the entire block** containing x, since the block has
at most t−1 other labels. The set attaining h therefore contains
no other label of this block. Each other member of that set in V
would have weight at most h. Thus x has a private witness.

At most k labels per block can have private witnesses, by restricting
those witnesses to the labels in question. For 1 ≤ t ≤ j,

    Pr[J ≥ t | V] ≤ min(1, k ⌈j/t⌉ / j) ≤ min(1, 2k/t).

For larger t the probability is zero. Sum at t = 1,2,4,… to get
O(log₂(2+k)) expected comparisons per arrival. Even the expected
sum of log costs conditional on an arbitrary fixed final input order
obeys the bound.

For a lower bound split the labels into k disjoint lists as evenly
as possible and request every nonempty prefix in each list. There
is at most one private label per list and the first labels attain k.
On inputs increasing along every list, all labels are records.
There are at least (k!)^⌊m/k⌋ interleavings, by independently
permuting each full layer, so a uniform choice forces Ω(m log₂ k)
average comparisons for k ≥ 2 by the binary decision-tree bound.
For k = 1 one maximum of m labels already needs m−1 comparisons.

## A family beyond a bounded number of prefix lists

Take all natural prefixes and every prefix with one label omitted.
Here k ≤ 2. Among three labels, no set can isolate the largest.
Yet the intact prefixes give triangular lists of arbitrary length.

Even representing each requested set as a union of prefixes of
w public lists requires unbounded w. Extend each list arbitrarily
to a permutation by appending missing labels. For fixed w and
sufficiently many labels, three labels a < b < c occur monotonically
in every permutation, with the direction allowed to vary. To see
this, repeatedly extract a monotone subsequence of length at least
the square root of the current size. The lengths of longest increasing
and decreasing subsequences ending at each position give distinct
pairs, proving the square-root estimate. No list prefix can include
b without a or c. But the prefix through b omitting a must do so.
This separates the structural tests, without claiming a lower bound
on other algorithms for this family.

## Applying it to matroid merges

Take any generating comparisons for a transcript P and a binary
layout of the labels. At each edge treat the two directions
separately. Form the bipartite graph of generating comparisons from
one shore to the other, ignoring the reverse direction. Let k be
the largest induced matching size of any of these graphs. One may
use all transitive comparisons, or choose a different generating
relation for each cut. Adding redundant edges can help or hurt.

Use the [range loss notation and delayed calls](RANGE_BILL.md)
with an expected per-label comparison rate C for ordinary matroids.
Exact minimum basis now costs, in worst-input expectation,

    O(n log₂(2+k) + Σᵥ dᵥ C(4sᵥ))

additional comparisons. The ranges use the full original transcript.
In particular bounded induced matchings and bounded ranges suffice
for expected linear comparisons, with no triangular width bound.
The earlier deterministic result for bounded ranges still applies.
The improvement is in the rate charged when some ranges are large.

**Preservation.** Before a delayed call, every new comparison is
internal to one shore of its cut. For live x,y on opposite shores,
x precedes y precisely when a path runs from x to a, traverses an
original generating arc a → b across the cut, then runs from b to y.
Use full reachability including equality on either end. Restrict to
live endpoints only after taking closure. For any induced matching
in the resulting relation, choose one witnessing arc per pair.
A cross arc between two chosen witnesses would concatenate with
the paths and yield a forbidden off-diagonal comparison. The chosen
arcs are therefore an induced matching themselves. This proves the
same k bound after arbitrary internal comparisons and retirements.

**One call.** Let U be its m live labels. For every live exterior
label y take the set of its U predecessors. Compute the sorted maxima
above. This gives the entire exterior order for the early scan of
[conditional membership](../packets/VIRTUAL_RANGE.md), placing each y just
after its maximum, or first for an empty set. Resolve slot ties by
a fixed linear extension. Use sorted minima of successor sets for
the late scan. Both families have induced matching size at most k,
by preservation and transposition.

For either scan the exterior is now a known chain in a virtual order.
Scan that chain alone and again with U contracted. Common winners
win and common losers lose in the virtual order by diminishing
returns. The number of differing bits is at most m by subtraction
of ranks. Contract or delete the agreements **only in this virtual
solve**. The remaining ordinary matroid has at most 2m labels.
Comparisons involving a virtual exterior label use its known anchor
and the tie convention, hence at most one comparison inside U.
An ordinary solve costs O(m C(m)) by a single median split if needed.
Never record the virtual order as actual comparisons.

The two scans bracket the true bits and differ on at most R(U)
labels when U is interpreted as the live part of the original cut.
Thus the [same accounting](RANGE_BILL.md#the-accounting-lemma)
applies, with the new anchor cost replacing context discovery.
Fresh arrival permutations condition on each call's starting state.

## Checks and limits

[Lean](../../LinearMatroid/OrderedMaxima.lean) proves the threshold test,
the private-witness implication, its induced matching bound and
preservation under relational composition. The probability argument,
search accounting and application are written proofs.
[The implementation](../../scripts/check_ordered_maxima.py) checks all 786,432
pairs of a family of nonempty subsets and arrival order on four
labels, plus 600 larger cases. It checks every intermediate list
and comparison count. Its explicit incidence scans can be expensive.

This does not supply a low-cost preparation for arbitrary matroids.
Even an empty transcript has k = 0. The weighted range losses still
have to be controlled.
