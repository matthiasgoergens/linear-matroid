# Group by approximate circuit rank

[Shared representatives](SHARED_REPS.md) give exact expected
O(n log₂(2+kK)) comparisons for fractional exchange-edge covers
of width k and total weighted tree size Kn. This removes both the
log of log-star and the need for a per-label load bound.

[Hidden translations](../rivals/RIVAL_SHIFTS.md) force large load for fixed trees.

Which labels should meet first? A private pair is worth putting in
a tiny group. In a uniform matroid one group containing everything
is fine. Both choices follow from the same test.

A tree on a subset U **covers** a circuit C at gap d ≥ 0 if some
node S contains C and

    r(S) ≤ r(C) + d = |C| − 1 + d.

Use nonnegative weights on trees. Require each circuit to receive at
least unit weight of covers and each label to occur in trees of total
weight at most K ≥ 1. For fixed d the best K is a finite unweighted
linear programme. We allow free unweighted computation throughout.

**Theorem.** An exact minimum basis takes expected
O(n K log₂(2+(d+1)K)) comparisons on every input. Thus constant
load and constant gap suffice. This extends the [fractional cover
argument](TREE_SPANS.md). The trees may overlap arbitrarily.

## Finding a tree for a proposed group of circuits

Use the [component test](CIRCUIT_FOREST.md), allowing d extra rank.
For each listed circuit C form B(C) by taking the component containing
C after joining the elements of each listed circuit of rank ≤ r(C).
A tree covering the list exists exactly when r(B(C)) ≤ r(C)+d
for every C. The components themselves form a hierarchy, proving
sufficiency. Conversely the covering nodes for those circuits in the
component are connected by intersections. A largest one contains them
all and has rank at most r(C)+d. Binary refinement preserves the test.

## How a gap bounds a triangle

Fix the true greedy minimum basis G, breaking ties publicly. Each
outsider y has fundamental circuit Cᵧ in G+y. On a tree request
**all** arcs x → y for x in Cᵧ−y whenever that tree covers Cᵧ.
These inequalities are true by greedy. Keeping whole columns matters
because the proof uses the absence of arcs.

Consider a triangle of length s ≥ 1 as in
[simultaneous packs](SIMULTANEOUS_PACKS.md). Let A be the subtree
side of the edge cut. The node S covering C₁ = Cᵧ₁ contains A
since C₁ crosses the cut. Start with C₁−y₁. For j = 2,…,s insert
the endpoint of pair j lying in A. Each insertion raises rank.

Indeed the hyperplane cl(G−xⱼ) excludes both xⱼ and yⱼ. It contains
the starting set because xⱼ → y₁ is absent, all earlier sources
because they are distinct from xⱼ, and every earlier target yᵢ
because xⱼ → yᵢ is absent. This works in either direction. Hence

    r(C₁) + s − 1 ≤ r(S) ≤ r(C₁) + d.

So k=d+1 suffices. This calculation also applies to just the
specified columns on any tree, regardless of the other trees.

## Sampling and repairing

Independently sample each tree of weight w with probability min(1,8w).
The expected sum of tree sizes is at most 8Kn. On each sampled tree
run simultaneous packs with k=d+1 and δ=1/(2048K). Take any linear
extension of the combined comparisons and compute its greedy basis H.
These are all the operations needed for prediction.

For the analysis let Z be the union of the exceptional sets. Its
expected size is at most n/256. Let L count outsiders whose fundamental
circuits received no sampled cover. These circuits were fixed before
sampling, so E L ≤ n exp(−8).

Contract Z and run greedy in the same extension on the remaining
labels. Its answer is a subset of H since adding Z to every preceding
prefix can only increase its closure. Exactly r(Z) members of H
disappear. Each covered outsider outside Z is now rejected since its
whole fundamental circuit minus itself is contracted or earlier.
Thus |H−G| ≤ L+r(Z), with expectation less than n/96.

This works on every minor. To contract a set, take a basis B of it.
Every residual circuit C lifts to a circuit D in B ∪ C containing C
by minimality. If S covered D, its remaining node S' satisfies

    r_minor(S') ≤ r(S) − |B ∩ S| ≤ |D| − 1 + d − |B ∩ S| ≤ |C| − 1 + d.

Deletion simply intersects nodes with the surviving labels. Empty
trees can be dropped and load never increases. For a dual minor use
the corresponding primal minor with reversed order and complement the
prediction. [Fresh prediction and repair](../repair/PREDICT.md) gives the
claimed Las Vegas bound.

## One extra rank can save unbounded load

Take 2r labels, r ≥ 4. Fix r−2 common labels S and disjoint pairs
Pᵢ on the remainder, using as many as possible. Declare all r-sets
bases except S ∪ Pᵢ. Indeed two forbidden sets meet in r−2 labels,
so at most one replacement for a fixed departing label can fail.
If there is only one possible replacement it gives the other basis.
Every (r−1)-set extends, and adjoining any outside label to a forbidden
set gives full rank. Thus each forbidden set is a circuit-hyperplane.

At gap zero each needs its own exact node. They pairwise cross, so
every label in S has load at least ⌊(r+2)/2⌋ even fractionally.
At gap one the root alone covers all circuits. This separates the
criteria, without implying any lower bound for optimisation.

## Splitting a column across trees

Here is a version that does not require covering circuits. Fix the
weighted trees publicly. For **every** basis G suppose we can choose
on each tree a subgraph of the fundamental exchange graph at G with
directional triangular lengths ≤ k. For each outsider y partition
its incoming arcs into at most b ≥ 1 bundles. For each bundle require
weight ≥ 1 of trees whose chosen graphs contain that whole bundle.
The graphs and partitions may depend on G. No comparison needs to
discover them.

Set a = ⌈ln(1024b)⌉. Sample with probability min(1,aw) and use
δ=1/(256aK). Each outsider misses some bundle with probability at most
b exp(−a). The same proof gives expected
O(n aK log₂(2+k aK)) comparisons for exact optimisation. For minors
lift the basis by adjoining a basis of the contracted set and extending
to an original basis using deleted labels. Exchanges on surviving
labels are precisely the induced exchanges, since the residual ground
set together with the contracted set has fixed closure under any such
basis replacement. Restrict graphs and bundles to surviving endpoints.
An induced restriction creates no new triangles, and suppressing unary
nodes leaves only cuts inherited from the old tree.

For an integral collection of total volume V one can instead run all
trees with δ=n/(256V) when V ≥ n, dispensing with the bundle bound
entirely (use δ=1/256 for smaller positive V). The open issue for
fractional edge coverage is that a *single* missed neighbour may
spoil a column. A small miss probability per edge does not bound
the number of spoiled columns independently of their sizes.

[Lean](../../LinearMatroid/SimultaneousPacks.lean) verifies rank growth
given the separating sets and the gap arithmetic. The exchange
interpretation, tree construction and probabilistic reduction above
are written proofs.
