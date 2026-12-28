# Test all binary cuts to find a hidden partition

[Stopping a packed prediction](DISCOUNT_TREES.md) suggests trying to
finish a quarter of the labels. Here we can also make progress while
keeping **every** label. The child ranks must then spread out. The
partition may depend on the unknown optimal basis and need never be
encoded, even when its blocks have no natural order.

[Overlapping scopes](SCOPE_PRICES.md) combine separate local chains
using one global basis mask and a shared random sample.

## A class closed under minors

Fix a minor-closed family F with an exact expected linear comparison
algorithm, for example the laminar matroids. Include the empty
matroid. Fix an integer t ≥ 1. Suppose for **each basis G** of M
there exists a partition into blocks such that

* the projection onto each block U, obtained by contracting G outside
  U and deleting the other exterior labels, belongs to F,
* for every red-blue colouring of the blocks, the bipartite graph of
  fundamental exchanges at G between red winners and blue outsiders
  has induced matching number at most t.

Here winner means member of G. A matching is induced if there are
no other edges between its endpoints. Taking the opposite colouring
also tests the reverse direction. A sufficient condition is induced
matching number at most t in the graph of **all cross-block** edges,
with internal edges erased.

**Theorem.** This class is minor-closed and admits exact optimisation
in expected O(n log₂(2t)) weight comparisons on every input. The
constant can depend on F. There is no limit on the number of blocks,
the total number of crossing edges or the induced matching number
inside the blocks. Unweighted searches may be exponential.

For minor closure, lift a basis of the minor to one of M by adding a
basis of the contractions and extending over deleted labels. The
added extension is independent even over the surviving ground and
the contractions, so fixing the exterior according to this lift
gives exactly the minor. Projections compose and fundamental graphs
restrict to induced subgraphs. Intersect the witnessing blocks with
the surviving labels. Their projections are minors of the old ones,
and each colouring extends. The same proof handles duality if F is
dual-closed, by complementing bases and reversing edges.

For example take m disjoint pairs, capacity one each, and truncate
to rank m−1. At every basis, all but one pair have one winner.
Every winner can exchange with both members of the empty pair and
with its own mate, and has no other exchanges. The full graph
contains an induced matching of size m−1. The crossing graph is
complete bipartite apart from isolated vertices, so t = 1. The
matroid is connected for m ≥ 2. More generally truncate a direct
sum of arbitrary uniform quotas to any feasible rank. A crossing
exchange is possible exactly when the outsider's block is below
quota. This gives the same bound. These examples also have direct
quota solvers.

## One pass, simultaneous over cuts

Fix the real greedy basis G for the proof. Choose 0 < η ≤ 1.
In O(n log₂(2t)/η) deterministic comparisons we can arrange the
following simultaneously for **all** disjoint label sets R,B.

> If the exchange graph from winners in R to outsiders in B has
> induced matching number ≤ t, all its edges except those incident
> to at most ηn vertices are certified by the transcript.

Use the [price menu](../prices/PRICE_CHAIN.md#4-counting-prices-via-a-forbidden-minor)
for each hypothetical basis and each pair of masks. On this
rectangle only, describe the latest neighbouring winner of every
nonisolated outsider by the counts of selections. The actual
assignment uniquely maximises the sum of selected positions and
so is determined by the counts. Require the other neighbours
to precede the selected one. An antichain of selected winners
gives an induced matching to distinct selecting outsiders. Thus
the true order on selected winners can be sent using at most
ceil(log₂(t+1)) bits per winner by choosing among current minima.
Send their set of ranks by a bit mask. Give each nonisolated
outsider the rank of its selected winner and each winner the
minimum of incident prices. Arbitrary blanks suffice elsewhere.

The union of these menus costs O(n log₂(2t)) bits including the
basis and masks. The two searches in the price proof bound the
exception count for **each** correct proposal on its own edges.
They run once on the union. No union bound is involved. In
particular the rectangles can be chosen after the comparisons.

Now take any qualifying hidden partition. In the graph of
uncertified crossing edges take a maximum matching of size k.
Colour whole blocks independently and fairly. In any colouring
at most ηn matching edges go from red to blue and at most ηn
go from blue to red, by the two rectangle guarantees. On average
k/2 edges change colour. Hence k ≤ 4ηn. By bipartite matching
duality the entire residual crossing graph has a vertex cover of
size ≤ 4ηn. One can use both tests as a single rectangle menu on
the disjoint union of the two orientations, with width ≤ 2t,
to halve the constant.

**Public extraction.** Search all bases A and partitions with
solvable projections for the smallest cover of cross-block
exchanges not certified winner-before-outsider at A. Include
certified backwards edges in this test. The hidden choice shows
that a cover of size ≤ 4ηn exists. Solve the projections at the
public A. By [improving cuts](../exchanges/IMPROVING_CUTS.md)
their union misses at most 4ηn true winners. Its size is correct
even when it is dependent. No order on blocks is required.
Take η = 1/384 and use [fresh repair](../repair/PREDICT.md) on
minors. If F is not dual-closed, on a reversed dual call first
complement back to a minor of M for prediction and complement the
answer on return. This proves the theorem.

## How much must a split buy?

We can drop the requirement that every projection is easy.
The following version is useful even when the class of inputs
is all matroids. Fix d ≥ 1. For a task of size m and rank r put

    Φ(m,r) = m + 4 r(m−r)/m,      Φ(0,0) = 0.

A partition at A gives projections of ranks rᵢ = |A ∩ Uᵢ|,
sizes mᵢ. Designate any of the easy projections for immediate
solution. Charge the remaining ones to the next round. Write

    D = Φ(m,r) − ∑ pending Φ(mᵢ,rᵢ).

With ρ = r/m and ρᵢ = rᵢ/mᵢ the exact formula is

    D = ∑ finished Φ(mᵢ,rᵢ) + 4 ∑ all mᵢ (ρᵢ−ρ)².

Expand the square using ∑ rᵢ = r. Thus a linear total absolute
deviation ∑ |rᵢ−ρmᵢ| ≥ γm alone pays at least 4γ²m by
Cauchy-Schwarz. This handles even an unordered partition into
two completely unsolved projections.

**Sufficient condition.** On each required input there is a hidden
partition at the optimum satisfying the binary cut condition and
D ≥ m/d. Require this on all needed minors, including the pending
projections. Then exact optimisation uses expected
O(d³ n log₂(2t)) comparisons. A preliminary O(m) comparison
experiment is allowed. In that case test induced matching number
in the graph after erasing exchanges it already certified. The
graph is still public given a hypothetical basis. The induced
matching bound need only hold there.

Indeed, use η = 1/(1536 d²). In public extraction maximise

    D − 192 d e,

where e counts the vertices of a cover of uncertified crossing
edges. The hidden witness scores at least m/(2d). Recurse on
the public pending projections, which are ordinary minors even
for an unordered split. Across all visits v, summing gives

    ∑ mᵥ/(2d) + 192 d ∑ eᵥ ≤ Φ(root) ≤ 2n.

This also proves termination. Local errors add by improving cuts
and the triangle inequality for equal-sized sets. Hence total
misses are at most n/96. The comparison bound follows by summing
the pass costs and applying fresh repair. Integer prices are
possible too. For example one may sum finitely many concave
hinges min((a−j)r, j(m−r)) to reward crossings of selected rank
fractions j/a.

## What still obstructs the argument?

A direct sum of large hard problems with identical rank fractions
can split perfectly without releasing any potential. And an
induced matching across a cut can be large even when ordinary
comparisons on its pairs would suffice. We have no general proof
that a cheap preparation makes one of these progress tests work.

In fact the binary cut condition has an equivalent minor
description for a **fixed** partition tested at every basis.
It forbids a minor consisting of t+1 disjoint parallel pairs
whose pairs each run from a red to a blue block, for any colouring
of the blocks. An induced matching in a rectangle gives this minor
by projecting onto its endpoints. Conversely take the red members
as a basis of the paired minor and lift it to M. Projection
preserves exactly the induced graph on these labels, giving the
forbidden matching. Without colours, a matching of 2t+1 split
parallel pairs always has a colouring separating at least t+1
pairs. One can orient each separated pair independently when
choosing the basis of the minor.

This also limits a possible relaxation. Suppose every matching
of crossing edges has a fraction α > 0 of its edges inside some
rectangle of induced matching number ≤ t. Even allowing that
rectangle to depend on the matching, any induced matching across
a red-blue cut has size ≤ t/α. All the captured pairs still
induce a matching. So this change alone buys only a constant
factor for fixed α.

[HiddenCuts.lean](../../LinearMatroid/HiddenCuts.lean) proves the
fair-colouring identity and transfer for lists of block pairs
including repeats, the potential accounting after scaling to
integer units, and the rank hinge identity. The menu construction,
minor argument, projected optimisation and real-valued variance
calculation are written proofs.
