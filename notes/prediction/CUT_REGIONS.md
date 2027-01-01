# Recover many hidden regions and solve across them

[Cut screening](CUT_ATOMS.md) leaves a constant number of large
pieces. Here we allow arbitrarily many regions, with **no public
partition**. The first application is to private fallback assignments.
We can throw away the dense interiors and solve just one sparse
assignment across the regions. A second application uses regional
votes on arbitrary matroids.

## The graph problem

Use a simple public graph on n labels. Each edge is active when a
specified weight comparison holds. Call the hidden active graph F.
Isolates can be found by batched extrema and set aside. Set

    H = 1+log* n,   L = ⌈H log₂(2H)⌉,   P = ⌈L(1+log₂ L)⌉.

Assume d ≥ P, u = ⌈n/d⌉, and fixed constants C ≥ 1 and 0 < η < 1.
On nonisolates suppose

* degrees are between ηd and Cd, allowing at most u exceptions
  to the lower bound,
* some partition p cuts at most Cn active edges,
* every T containing at most half of each p-part and at least u
  vertices has at least ηd|T| active boundary edges.

For example, disjoint regions with internal edge expansion ηd
through half their size meet the last test, irrespective of how
they are wired together. This condition differs from expansion
just up to a small fraction of each region.

**Recovery theorem.** In expected O(n) comparisons we can produce
a partition q that, with constant probability, agrees with p
after discarding O(u) vertices. Agreement means exactly the same
equivalence relation on all remaining vertices. We can also learn
all active edges between q-parts on a good trial for expected
O(n) additional comparisons. No guarantee is needed on other
weight orders. This is a randomised preparation for an always
exact algorithm below.

## What to ask of the sample

Write ∂_R p for the number of edges of a multigraph R cut by p.
Call T thin for p if it contains at most half of each p-part.

Take the [two samples](CUT_ATOMS.md#two-samples), replacing P in
the round count by d. Thus J = ⌈(16/η) ln d⌉ and the individual
arc probabilities are j²/d. The estimates there apply for large
d, with u = ⌈n/d⌉. In particular Ju = O(n), the expected number
of missing requests after the analytical discards is O(u), and
E ∂_R p = O(u) by applying the per-edge bounds to the Cn cut edges.
One can take d ≤ n/η whenever there is a nonexceptional vertex.
If there are at most 2u nonisolates just predict them arbitrarily
and repair. Otherwise a linear pilot estimates d to constant
factors as in [cut screening](CUT_ATOMS.md). More explicitly the
mean of the pilot count is between ηd/2 and Cd, so take the count
divided by 2C, clamped below at ηP/(8C). On a good pilot the
estimate lies between ηd/(8C) and d. Use the estimate for sampling
and increase the degree and budget constants accordingly.

With high constant probability the following hold together for
sufficiently large fixed constants B₀ and M₀, with B = B₀ u.

    ∂_R p ≤ B,
    |T| ≤ M₀ u + 2 ∂_R T    for every T thin for p.             (1)

Indeed the [cycle count](CUT_ATOMS.md#why-small-sparse-cuts-cannot-hide)
only used expansion on the sets being tested. Use it for every
thin set of size at least u, summing over sizes through n. Removing
tree components leaves a thin set, so the same proof applies.
There is one union bound over vertex sets, independent of the number
of regions. The two remaining estimates use Markov's inequality.

## A test using no further comparisons

For partitions p and q let err(p,q) be the fewest errors predicting
q's part ID from p's part ID by an arbitrary function. In each p-part
keep its largest intersection with a q-part. This is directional.

On (1), for **every** q with ∂_R q ≤ B,

    err(p,q) ≤ 2(M₀ u + 4B) =: k.                             (2)

Inside each p-part distribute its nonempty q-intersections into
two bins, putting the next intersection into the lighter bin.
The final imbalance is at most the largest intersection. Therefore
the smaller bin pays at least half the local error. The union T
of smaller bins is thin and every edge leaving it crosses p or q.
Apply (1). It matters that we charge the additive u just once.

Search for any q with ∂_R q ≤ B satisfying

    err(q,r) ≤ k for every partition r with ∂_R r ≤ B.

The hidden p passes by (2). Now err(p,q) and err(q,p) are both
at most k. Outside the two error sets, each ID determines the
other, proving recovery. The directions also give separate bounds
for any matching W in F,

    ∂_F q ≤ ∂_F p + Cd k,           ∂_W p ≤ ∂_W q + k.          (3)

Indeed a new boundary edge needs an endpoint where predicting
the new ID from the old failed. Its degree is at most Cd in F
and at most one in W. Thus O(n) active edges cross q. Ask all
public cross comparisons, guessing inactive, using the
[few-surprises algorithm](../batches/BUCKET_GRAPH.md).

## Private fallback assignments

Take the [assignment problem](../certificates/SWITCH_LISTS.md)
with one private item per job. Use the graph of real eligibility
edges where the real item is cheaper than the fallback. Assume
the graph hypotheses and that some optimal assignment W has
O(n/P) real matches internal to p-parts. Every matched real edge
is active, since switching back to its fallback would otherwise
improve the assignment. No restrictions apply to assignments of
other costs.

**Then exact optimisation costs expected O(n) comparisons.**
Keep every fallback edge and the learned active cross edges of q.
By (3) only O(n/P) matched edges were omitted. Solve the retained
graph by [sparse assignment](../adaptive-tests/ADAPTIVE_BALLS.md).
The [trimming lemma](../certificates/SWITCH_LISTS.md#a-loss-of-one-per-omitted-assignment-edge)
bounds the prediction error by twice the omissions. Use
[single prediction repair](../repair/SAMPLE_POTENTIAL.md).
For a fundamental assignment on any matroid, a further
[component rank loss](../certificates/SLOT_LISTS.md) of O(n/P)
is affordable by the same repair directly in the original matroid.

A useful sufficient condition for the matching hypothesis is that
O(n) active edges cross the assignment winner cut. Take the
minority winner-status vertices in each p-part, breaking ties
arbitrarily. Their union is thin and its boundary is contained in
the union of the two cuts. Thus there are O(u) minorities, since
above u the expansion estimate applies. Each internal real match
touches one of them. The matching hypothesis alone is weaker,
since it only counts edges of one witness.

**Example.** For d = P make many disjoint complete bipartite
regions with d vertices on each side. Pair the regions. In one
region of a pair give the real items and fallbacks price bands 1
and 2 respectively, in the other use 3 and 4. Add a perfect
matching from the band-1 items to the band-4 jobs. Break ties
within each band. The cheapest half is feasible via these cross
matches and the band-2 fallbacks. A set of a jobs and b items
in one region with a+b ≤ d has d(a+b)−2ab ≥ d(a+b)/2 boundary
edges inside that region. Small-set expansion in the entire
graph fails on unions of pairs. One can also wire the band-1
items to band-4 jobs across pairs by any perfect matching.
The proof does not have to identify which regions use which bands.

## A different decoder for arbitrary matroids

Suppose F meets the graph hypotheses and O(n) active edges cross
the true winner cut. Any public comparison graph will do. As above
only O(u) vertices disagree with the majority bit of their p-part.
Suppose a linear-comparison procedure gives one vote per label,
allowing abstentions. In each p-part require that votes for its
majority bit outnumber votes against by at least a fixed positive
fraction of the part size. Parts of total size O(n/P) may fail.
The procedure need not know p. For instance, one can use the
distinct certified winners and losers from fundamental extrema
if they have this coverage.

Vote in q instead. Discard the at most 2k vertices where one
of the two ID maps failed, just for the analysis. The nonempty
remaining parts correspond bijectively. If a corresponding
q-part gets the wrong majority, the original margin is at most
the number of removed and inserted vertices. Summing, the
affected parts have total size O(n/P), including arbitrary votes
on the exceptional parts and parts disappearing entirely.
This gives the required O(n/P) bit errors even if the initial
vote vector itself had linearly many errors. Repair once.

For either decoder cap each trial at a sufficiently large constant
times n comparisons. On the good event the fresh solves have
linear conditional expected cost. The initial sampling also has
linear expected cost, so Markov gives constant success probability
per independent attempt. Abort on a missing partition or exhausted
budget. Return only completed exact repairs. Interleave the
[general solver](../general/FUTURE_TREES.md) to handle failed
hypotheses. As usual the constants can be fixed for the class,
and bounded P allows the general solver outright.

[Lean](../../LinearMatroid/CutRegions.lean) checks the two-bin
inequality, mutual prediction from the test, the two graph
budgets, agreement off the exceptional sets and the vote margin
charge. Sampling and the application to optimality are written
proofs. A remaining challenge is to avoid any required vote
margin or assignment hypothesis for arbitrary matroids.

[Fractional row sampling](REGION_VOTES.md) replaces prior votes
by a test on the unweighted matroid and the proposed regions.
