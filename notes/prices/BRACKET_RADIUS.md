# How far can an unresolved exchange path go?

[Grouping offers](CAP_PACKING.md) forces nesting in processing order.
With a chain already available we can instead refine **both endpoints**
of every surviving edge. A single public graph then controls entire
paths, even though we never learn the optimal basis during preparation.

## Statement

Fix a certified sorted chain, with slots numbered by how many chain
elements are cheaper. Give each of n other labels v a known nonempty
interval of possible slots. All slot tests cost at most one weight
comparison. Use strict priorities with public tie breaks.

Partition the slots at the starts and just past the ends of the given
intervals. Call the resulting consecutive pieces cells. We only need
tests at cell boundaries. Write I₀(v) for the range of cells of v,
m(v) for its size, and

    L = (1/n) Σ_v log₂(1+m(v)).

Fix a menu of at most 2^C directed graphs on the n labels. An entry
is true if all its arrows point from cheaper to dearer. For an
integer r ≥ 1 and 0 < ε ≤ 1 we can deterministically spend

    O((r²/ε) (C + n log₂(2+L)))

comparisons to learn refined intervals I₀(v) ⊇ … ⊇ Iᵣ(v).
Construct a public undirected graph H on these labels. Join a,b
only if they are still incomparable and for every i from 1 to r

    Iᵢ(a) ⊆ Iᵢ₋₁(b)    and    Iᵢ(b) ⊆ Iᵢ₋₁(a).

Include all such pairs. For **every true entry** outside at most
εn exceptional vertices, every uncertified edge belongs to H.
The exceptions may depend on the entry. The algorithm sees neither
the entry nor the exceptions.

For any v, all the original intervals of its closed radius-r ball
in H contain **every cell of Iᵣ(v)**. Just follow a walk outwards,
dropping one index per step. A shorter walk can start at a smaller
index by refinement. Thus two disjoint original intervals have
distance greater than 2r, by taking a midpoint of any shorter path
or path of length 2r. These statements concern the public graph
itself, including paths switching between candidate bases.

There are at most 2n+1 cells. If D is the maximum number of original
intervals at one slot, Σ m(v) ≤ (2n+1)D by counting incidences.
For C = O(n) and fixed r, ε the comparison bound is therefore
O(n log₂(2+log₂(1+D))). Linear cost already holds for bounded L,
even with unbounded D. For example if all intervals coincide there
is only one cell inside each. In that case the conclusion can also
be vacuous.

## One pass with fixed source intervals

Write [a_s,b_s] for each input interval **to this pass**, and p_s
for the unknown true cell. Process all labels as targets in any
order, using the pass input intervals as sources throughout. The
old interval stays available even after processing its owner.

For a target t with new interval [l,u], require containment inside
each adjacent source's old interval, unless the edge is certified
or exceptional. First take incoming arrows s → t. Put

    z_s = min(b_s, min { b_j : s → j }).

This is known to a decoder given the menu entry. A true entry has
p_s ≤ z_s because p_s ≤ p_j ≤ b_j. Equality of cells is allowed.
For sources with no outgoing edges use b_s. Maintain c_s initially
z_s, taking the minimum with each adjacent target's u after that
report. Thus p_s ≤ c_s ≤ z_s. For outgoing arrows of a target,
run a second copy reversing arrows and reflecting cell numbers.
This ensures both inclusions without reversing processing time.

On a nonsingleton report consider the following predictions in one
orientation.

* If any source lower endpoint a_s lies in [l,u], predict the
  largest adjacent a_s. It is at most p_t, so it works.
* If some neighbour satisfies l ≤ p_s and z_s ≤ u, use the
  [disjoint window scan](CAP_PACKING.md#a-choice-of-safe-guesses-for-each-source)
  on [c_s,z_s]. Every point of that window works. Send the count
  of selected points strictly above u and predict the next point.

Mark t when either prediction works in either orientation and
choose one. If neither applies and containment fails for an edge,
then **p_s < l**. Indeed a_s ≤ p_t ≤ u rules out l < a_s by the
first test. Thus b_s < u, so z_s ≤ u and the second test proves
the claim by its absence. A singleton [l,l] has the same implication
without either test, since p_s ≤ l and equality gives containment.

## Local cost of the high scan

For a rejected window we have u < c_s ≤ z_s. The entire cut range

    u < v ≤ z_s

is inside the old intervals of **both** s and t. For the source use
a_s ≤ p_s ≤ p_t ≤ u. For the target use z_s ≤ b_t. This last step
is why we tightened the initial offers using all the old neighbours.

Use a perfect binary tree on cell numbers padded on the right.
The split between u and z_s belongs to the path of each leaf.
As in [the cut argument](CAP_PACKING.md#the-counting-argument),
charge s if v ≤ c_s and t otherwise. Source tokens are unique
because the cap falls below v. Target tokens are unique because
the rejected windows are disjoint. The path for s always uses the
same z_s, and t faces just one scan in this orientation.

Keep only path cuts inside the label's original interval. This costs
at most 1 + ⌈log₂ m(v)⌉ tokens per role. Indeed let k = ⌈log₂ m(v)⌉.
Except for the last k splits every cut is a multiple of 2^k relative
to the first leaf. At most one such multiple is in the interval.
Reflection preserves lengths. Thus O(n(1+L)) bounds the total
rejections, and stars and bars codes all counts in O(n log₂(2+L))
bits. The cut lists are solely for counting.

## Making the forecasts effective

Use the [weighted tape construction](FORECAST_CHAIN.md#from-messages-to-marks)
with D₀ = C + O(n log₂(2+L)) bits for the entry, flags and counts.
Given past reports each tape can predict its cell before the next
report. Invalid predictions can abstain. At each target mark heavy
cells by the cumulative scan with parameter F = 2^b, restricted to
its current interval. Locate the cell among the marks by binary
search, testing equality by the two boundaries. On a hit report
the singleton. Otherwise report the intervening run of unmarked
cells. This takes O(b) comparisons. On a nonsingleton multiply by
F the weight of each tape predicting inside that run. The population
at most doubles per target. Thus each tape has at most (D₀+1+n)/b
successful nonsingleton predictions. Choose b to make this at most
εn/(2r). Omit these marked targets for the true tape.

For each source take the minimum new lower endpoint l of its remaining
adjacent targets failing containment. This can be computed from the
entry, mark mask and public intervals. The argument above guarantees
p_s < l for a true record. The [row lemma](CHAIN_PROBE.md#the-row-lemma)
over all entries and masks certifies these tests except on εn/(2r)
sources in the two orientations together, using O(r(C+n)/ε)
comparisons. A certified test proves every corresponding direction
through the intervening chain boundary. Keep the reported intervals
for the next pass, even if these extra comparisons imply tighter ones.
This proves the claim on taking the union of exceptions over r passes.

## Using the graph without the optimum

For a matroid on these n labels take all fundamental graphs, encoded
by basis masks. The chain can be external comparison data. If it is
part of the matroid, first settle its incident exchanges with the
[chain search](FORECAST_CHAIN.md#applying-the-mechanism) and allow
its additional exceptions, counting chain labels too in the menu
and cost. Certified chain vertices can be singleton blocks when
all their incident directions are settled.

Find a basis B and a smallest vertex mask Z covering every exchange
at B outside H whose required direction is not certified. Count a
known backwards comparison as uncertified. The actual optimum
witnesses |Z| ≤ εn in the external-chain case. This search requires
only the transcript. For any further deletion set A, make Z and A
vertices singletons and use the components of H minus those vertices
as blocks. Every improving exchange at B crossing blocks meets
Z ∪ A. The [block minor theorem](../exchanges/IMPROVING_CUTS.md) now gives an
answer missing at most |Z ∪ A| winners by solving the blocks with
external membership fixed to B.

In particular, given two sets of labels with disjoint original
intervals across the sets, one can separate them by deleting at most
n/(2r) further labels. Use the smallest of the first 2r positive
distance layers from the first set in H. Neither terminal set is
deleted. No extra comparisons select this separator.

**Arbitrarily many terminal groups at once.** Choose any family
of groups with disjoint intervals across different groups, allowing
arbitrary overlap inside a group. Around each group take its first
r positive distance layers. These collections are pairwise disjoint
by the distance bound. Delete the smallest layer per group. The
total number deleted is at most n/r, no terminal is deleted, and
no surviving component meets two groups. Thus the prediction loses
at most εn + n/r winners regardless of the number of groups.

For instance, cut the original slot line into bands in hindsight.
Each label whose original interval fits in a band becomes a terminal
of that band. Even a label spanning many bands can occur in only
one resulting block. The procedure also works on the final intervals
as terminals if separation is checked in the public graph directly.
No small block size is guaranteed when many labels span bands, and
a ball with a common cell can still be large.

[Lean](../../LinearMatroid/BracketRadius.lean) proves the short local cut
list bound, the failed inclusion implication and propagation along
walks. [Cap packing](../../LinearMatroid/CapPacking.lean) supplies the
disjoint windows and distinct charges. The composition with the
forecast and matroid algorithms remains a written proof.

[Separating all disjoint pairs](INTERLEAVED_CUTS.md) gives an interval
dynamic program for finding a common slot per block and a Ramsey
obstruction to deriving a cheap universal separator from radius alone.

[One shared forest](FOREST_RADIUS.md) improves the worst-case radius bound and forces geometric shrinkage.
