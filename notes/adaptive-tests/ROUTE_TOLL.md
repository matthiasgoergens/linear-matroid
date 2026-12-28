# Stopping before exponential growth gets expensive

[Learning overlapping hidden partitions](ADAPTIVE_BALLS.md) gives
expected **linear comparisons** for sparse transversal presentations
and sparse directed linkage networks, even with exponential growth.
The proof uses symmetric exchanges and free structural computation.

[Routing through submodular tables](LOCAL_TRANSPORT.md) extends the
sparse network bound to hidden variables and arbitrary local matroids.
Bounded-size union operands with O(n) incidences suffice, and slow
incidence growth gives linear comparisons.

[Optimising the schedule](RADIUS_SCHEDULE.md) gives matching upper
and lower estimates for the stopped recurrence and widens the graph
growth condition for expected linear comparisons.

Let H = 1 + log* n. For a family of job-slot graphs with n slots,
full assignments and O(n) incidences, we can find the exact minimum
cost slot basis using

    n · 2^O(√log₂(2H)) expected comparisons

on every input. This is o(n H^ε) for **every** fixed ε > 0. It
allows exponential growth, unbounded maximum degree and arbitrary
eligibility sets. The bound also holds for the dual and all minors
with the original size parameter. For directed graphs with n vertices
and O(n) edges it applies to selecting starts of disjoint paths to
a prescribed set of exits.

The bound falls short of linear. It is a theoretical improvement over
applying [the general algorithm](../general/FLOOD.md) as a black box to the
whole problem. The comparison model allows free structural search.
No claim about efficient machine time or priority is intended.

## Count routes in bits

In the bipartite graph give each vertex v toll

    c(v) = ⌈log₂(1 + degree(v))⌉ + 1.

Let B be the sum over vertices. In fact only B = O(n) is needed,
allowing some dense pieces. There are at most n jobs by feasibility.
For the sparse case use log₂(1+d) ≤ d on integers.

The cost of a path includes **both** endpoints. From a fixed starting
vertex at most 2^r endpoints can be reached with cost at most an
integer r. Pay the current vertex, then specify either stop or the
next neighbour within the paid bits. Alternatively for toll c ≤ r
the count is at most 1 + degree(v) · 2^(r−c) ≤ 2^r by induction.
This even counts walks with multiplicity.

Superpose assignments for two greedy bases. As in
[radius repair](../repair/RADIUS_REPAIR.md#an-application-to-matching-and-linkage-networks),
the paths pairing the differing slots are vertex disjoint and each
pair reverses its order. Total cost is therefore at most B. Fix t ≥ 2
and compare slot pairs at cost at most ⌈2Bt/n⌉. If two orders agree
on all those pairs, their greedy answers differ in at most n/t bits.
The graph has at most n · 2^O(t) edges. The reduction for directed
paths adds one job per nonexit, eligible at its own vertex and its
successors. It preserves linear incidence count.

## The stopping rule

More generally suppose the original matroid has comparison graphs
with error n/t and edge count n · 2^O(t), and all minors can be
solved in expected O(mL) comparisons on m labels for a common L ≥ 2.
We obtain the bound

    O(n · 64^⌈√log₂ L⌉).

Use the [depth schedule](../repair/RADIUS_REPAIR.md#paying-for-repeated-errors).
Stop at depth D = ⌈√log₂ L⌉ with the supplied exact solver.
The original early exit at t_d > n is also valid. Until stopping,
at depth d the expected sum of live sizes is at most n/2^(d²).
The expectation is over a fixed input order. In each call on m
labels learn the graph induced on those labels with

    t_d = 2^((d+3)²).

Only edges among live labels require comparisons. The rest are fixed
by putting the contracted labels first and deleted labels last.
Thus the local expected bill is O(m(t_d + log₂(n/m))), including
the filters. The density surcharge sums to O(n) by the same
Cauchy–Schwarz calculation. The main term sums to

    O(n Σ_{d<D} 2^((d+3)²−d²)) = O(n Σ_{d<D} 512 · 64^d).

At the cutoff the remaining expected bill is O(nL/2^(D²)) = O(n).
Use L = O(H log₂²(2H)) from the general solver. The comparison bound
follows since √log₂(2H) = o(log₂ H). This argument does not assume
the sparse presentation survives as a small graph on the live labels.

[Switch networks](BUTTERFLY.md) show why simply replacing the graph
size by n · 2^o(t) is impossible for this class. Even on these sparse
instances there is room to improve the algorithm by allowing probes
to depend on earlier outcomes.

## An adaptive version for arbitrary matroids

Here is one way to allow those probes while still paying only for the
live labels. At each accuracy t run an adaptive sequence of batches
on the **original** matroid. The output may be any mask with expected
symmetric difference at most n/t on each strict order. Only the batch
answers are used. Each batch can be

* [unordered selections](../batches/BATCH_SELECTION.md) with Q the sum of the
  requested quotas, including pair comparisons as quota one,
* [matroid bases](../batches/BATCH_BASES.md) on subsets with Q the sum of squared
  ranks, or
* [corrected bases](../batches/BATCH_CORRECTION.md) with Q the sum of squared
  numbers of missing winners in the supplied reference bases.

Suppose that on each order, in expectation over the algorithm,
the sum over batches of 1 + log₂(2 + Q/n) is at most F(t).
For F(t) = O(t) the same stopped bound holds. For F(t) = O(t^α)
with fixed α < 1 the bound becomes **expected linear**.

Indeed simulate the predictor on the lifted order of the current
minor. In a selection query, fixed extreme occurrences are known,
leaving at most the original quota for the live batch. In a basis
query, scan the fixed prefix, contract it and restrict to live labels.
The selected suffix is computable without comparisons once the
live basis is returned. The rank cannot increase. For correction,
restrict the reference mask to live labels. Its symmetric difference
from the live truth is at most twice the original number of missing
winners. Choose a closest basis of the live problem for free, at
most doubling that symmetric difference. Hence the new Q is at most
four times the old one. These arguments apply separately to each
realised batch, including batches chosen from earlier reports.
Use fresh coins inside each solver. The original predictor sees
exactly the promised answers.

Return the predictor's live bits. Restriction cannot increase the
error count. The four-corner bound applies to arbitrary masks. Use
the **depth cutoff only**, since expected error below one does not
imply exactness. The expected prediction cost on m labels is at most

    O(m F(t) (1 + log₂(n/m))).

At depth d, concavity of x log₂(en/x) and padding to 4^d calls give
a total expected cost at most

    O(n · 2^(−d²) F(t_d) (1+d²)).

For F(t) = O(t) the extra polynomial in D is absorbed by the
2^O(√log₂ L) bound (not necessarily the explicit base 64).
For α < 1 the sum converges even with no cutoff. In that case
we may use D = ⌈√log₂ L⌉ with the general solver as before.

This criterion still has a limitation. If all queries are selections
and t is a sufficiently large constant, bounded F(t) permits truncating
both rounds and total quota at a large constant and a large constant
times n respectively, with arbitrarily small failure probability by
Markov. The [guarded cube bound](../lower-bounds/SELECTION_BARRIER.md) rules that
out for all matroids. The corrected basis primitive allows unbounded
rank and charges actual errors instead.

## Checks

[Lean](../../LinearMatroid/RouteToll.lean) checks the walk-count recurrence
and the geometric bill, alongside the earlier
[minor and depth identities](../../LinearMatroid/RadiusRepair.lean).
The total expectation and adaptive simulation are written proofs.
