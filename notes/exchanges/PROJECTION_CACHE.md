# Pay once for certified changes

[Balanced path cancellation](PROJECTION_PORTS.md) handles the copied rows and combines the cache with lifted screens beyond the two-contact case.

The [single-extension algorithm](PROJECTION_FAN.md) can have
logarithmically many rounds even when its deficit halves every time.
Here we eliminate the repeated linear cost of *certified* changes.
This leaves a bill just for the common labels that survive.

Minimise with strict prices, reference B and optimum G. Put
X = B−G, Y = G−B, k = |X| = |Y|. Assume only that H, the graph of
improving exchanges at B between X and Y, has maximum degree two.
An active contact means an improving exchange, possibly involving
a common label (one outside X ∪ Y). All contacts below refer to the
**original** reference.

**Theorem.** There is an exact algorithm with expected comparison cost

    O(n + Σᵢ aᵢ),

where aᵢ counts common labels still unclassified at the beginning of
pass i below. Choosing B is extra. The algorithm has no advice about
which labels change. Verify the result and fall back on failure as
in [cached pivots](ACTIVE_PIVOTS.md), with an abort on inconsistent
instructions or no progress.

Here is one sufficient condition for **linear** cost. Assign to each
common label z one of the following sets of three changes:

* an active neighbour of z of degree two in H, together with both
  its neighbours in H, or
* any three active neighbours of z among the changes.

If each change occurs in at most a constant number of assigned sets,
the result follows. One may split the unit charge fractionally among
sets. Unassigned labels are allowed at the cost of their individual
lifetimes. Neither the sets nor the assignment are algorithm inputs.

For example, take the binary bidiagonal path on k rows and columns
from [certified pivots](CHANGED_PIVOTS.md#why-a-constant-number-of-rounds-is-too-much-to-expect).
Add a unit row for each interior column, putting a one at that column
and arbitrary other entries across the columns. Put these extra rows
after the columns and before the original rows. The columns and extra
rows win, by triangularity on the original rows. The assigned
neighbourhoods have load at most two even if the extra incidence
matrix is dense and the original path needs many rounds.

## Keeping the answers nested

Maintain certified U ⊆ X and C ⊆ Y, initially empty. In a column pass
solve on B ∪ C, writing P for the rows dropped. Test each remaining
unclassified column separately by a circuit maximum at B−P+C as in
[single extensions](PROJECTION_FAN.md). A self return settles a common
column. Add P and all non-self returns to U. Next perform the same
pass in the reversed dual, interchanging U and C. Retain all old
certificates. If no non-self return is found the projected basis is
optimal, since every remaining true change would give one.

After each addition refresh the following two rules.

1. An unclassified label with three active certified neighbours is
   common.
2. An unclassified label touching a certified neighbour actively is
   common if that neighbour already has two active certified neighbours.

These follow from the degree assumption. To refresh, obtain the
three best active contacts of each unclassified label into the newly
certified batch, or all if fewer, by three shared extrema passes.
Combine with old lists. Store edges between certified vertices too.
For vertices certified together include a separate internal scan.
Every old-to-new edge was recorded while the new endpoint was
unclassified. Thus the update costs expected linear comparisons in
the batch size plus the number still unclassified before the update.
No query is needed on the whole old set.

Write mᵢ for k minus the size of the input certified shore at pass i,
starting at zero with m₀ = k. The [extension count](PROJECTION_FAN.md)
gives 2mᵢ₊₁ ≤ mᵢ. The deficit on the other shore is at most mᵢ₋₁
for i ≥ 1. Hence the sum of all visits to unclassified changes is
O(k). A single-extension query can ignore C and all retired common
rows. Its possible row targets are unclassified or belong to U−P,
of size at most mᵢ in the latter case. This leaves just the cost of
repeatedly solving the projections.

## Compress the first forest and contract in the second

Consider two consecutive solves **of the same polarity**. Call the
previous dropped rows P₀, empty at first. They still lose on the
larger restriction by greedy monotonicity. We show that the solve
costs expected O(|W|) plus amortised cache maintenance, where W is
the set of original rows outside P₀ that have not been settled common.
This includes at most k−|P₀| changes, the input deficit two passes ago.

In the dual of the restriction, maximise, using basis C. The winning
labels are exactly P, all original rows. For each candidate row its
active contacts in C are its endpoints. All other incident coordinates
are earlier in the dual order and can be used as predecessors. These
sets are known from the cache. Drop rows with no endpoints. Each
remaining row has one or two. Apply the
[two-forest algorithm](../graphic/PREDECESSOR_FOREST.md) to these
rows, including P₀. Use C as graph vertices and a root for missing
second endpoints. We need no edges for the coordinate labels of C:
they all lose. The forest proof still works verbatim because its
edge implications use the full earlier prefix, including any omitted
predecessors. Both forests together retain every winner and the
final forest has at most |C| edges, so the result is exact.

Here are the details that prevent a repeated charge for P₀.

* Ignore the root temporarily. The two-endpoint edges of P₀ form
  paths, isolated vertices and cycles, allowing parallel edges.
  Every coordinate has at most two incidences in P₀, **including**
  singleton edges to the root. No edge of W attaches at a coordinate
  with two such incidences, by rule 2. Thus cycles are isolated and
  on paths only ends can receive attachments. Each path has at most
  one old singleton to the root: two would give more P₀ edges than
  coordinates on the path, impossible by the improving matching of
  P onto C. This reasoning also covers isolated vertices.
* Maintain the worst edge in dual preference on each nonempty path
  of old two-endpoint edges. To include a singleton at the end use
  one further comparison if the path is queried. In the first forest
  suppress the entire resulting chain to its worst edge. Every other
  edge must be accepted: cutting it and the worse edge isolates the
  segment between them. Equivalently we contract the other edges and
  retain the worst between the ends. An untouched path is a tree
  attached at most at the root and needs no comparisons. An isolated
  cycle omits just its cached worst edge. At most 2|W| paths need
  attention since each touched path has an endpoint of a W edge.
  The compressed forest costs expected O(|W|) comparisons. Expand it
  before using the actual forest paths in the predecessor tests.
* The first forest may reject an old winner. The two-forest procedure
  then converts it to a root edge, since discarding a winner is
  impossible. In the **second** graph every edge labelled by P₀
  must be in the answer by correctness of that procedure. Contract
  them all before the second forest call. This leaves at most |W|
  edges. No second-worst path queries are needed.

Cache maintenance across solves only inserts two-endpoint edges.
An old singleton can acquire its second endpoint as C grows. A
two-endpoint edge never changes again. Each insertion concatenates
paths or closes a cycle, so comparing cached worst edges and the
inserted edge costs at most two comparisons. Components and paths
can be found by free structural computation. Maintain separate
caches in the two polarities. The total maintenance cost is O(k).
This completes the comparison accounting.

## Paying for common labels

If all three assigned changes are certified, the common label has
been settled by rule 1 or 2 at the latest. With load b, therefore,

    aᵢ ≤ b (mᵢ + mᵢ₋₁)    for i ≥ 1

when every common label has an assignment. Summing gives the claim.
More generally if the largest total load of any s changes is at most
K n^(1−δ) s^δ for fixed K and 0 < δ ≤ 1, geometric decay still
gives linear total cost.

## Why the remaining bill matters

Take k = 2^q−1 in the binary path above. Prefer smaller 2-adic
valuation on each shore (cheaper columns, dearer rows). At index
j = 2^(q−1) add k extra rows, each copying the incidence pattern
of row j on the columns. Give them prices between all columns and
all original rows. Again the original changes are exactly the path.

Without extra rows, after t passes the output shore contains exactly
the indices not divisible by 2^t. Indeed those from the previous
pass correspond to a stable batch on both shores. Eliminating odd
indices leaves the same bidiagonal matrix on the even indices,
by adding the next odd column to each even column with an odd entry
below it. This repeats on rescaling. In the remaining path singleton
queries return exactly the odd positions in the rescaled indexing,
since each adjacent pair contains an odd position and the last
index is odd.

The extra rows never change these results. They cannot displace an
original row in a solve on a subset of columns: the columns remain
independent on the original rows. In the reverse direction the
projection uses only the certified original rows. A single release
of an extra row there is identical on the column matrix to releasing
row j while j is still outside the input set. Thus it returns a
column and adds no new target beyond the ordinary tests. Each extra
row has only two contacts, and neither contact can be saturated by
certified rows while j is missing. All the copies survive through
the first q−1 passes. Hence the visit bill can be Θ(n log n).
This is not a comparison lower bound. In fact the
[two-contact algorithm](ACTIVE_PIVOTS.md) handles this example.
The open problem is to combine the savings without paying for
repeated visits to labels with highly concentrated attachments.

[ProjectionCache.lean](../../LinearMatroid/ProjectionCache.lean)
checks the cut implication for path suppression, contraction of a
known winner, the interior anchor inference and a geometric charge.
The representation by paths, cache implementation, full algorithm
and example are written proofs.
