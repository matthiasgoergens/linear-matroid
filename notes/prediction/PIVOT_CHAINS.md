# Two candidate partners per label from three orders

[A sorted sample](FLAG_SAMPLE.md) allows hidden blocks of varying sizes and nondecreasing quota fractions. A total defect of n^(1−ε) suffices for exact expected linear comparisons.

[Hidden uniform blocks with outliers](UNIFORM_SWEEP.md) allow arbitrary common block size and charge imperfect slices by the worst error of selection.

The [lattice examples](../lower-bounds/LATTICE_ROUNDS.md) hide a
different near-perfect pairing in each order. In those examples a
large exceptional set is necessary. Here is a restriction on how
much the pairing can vary in **any matroid**, and a one-round
algorithm when the number of exceptions is small.

Use a known n-label matroid, minimum bases and strict orders. Call
a consecutive pair pivotal if swapping it changes the greedy basis.
Equivalently both labels raise rank after the preceding prefix and
together they raise it by one. The earlier one wins. Pivotal pairs
cannot overlap since the second label loses. We allow a designated
subset of the pairs, counting every remaining label as a singleton.

Consider any public family of possible orders with at most h
singletons in each. The pairs and singletons can be completely
hidden. We can take the family of **all** orders satisfying this
promise. Unless stated otherwise take h ≥ 1.

* Among **three** orders at most 4h³ labels can have three distinct
  partners, with all three partners defined.
* Before seeing any weights we can make a graph of maximum degree
  two containing all but O(h + √(nh³)) of the actual pairs on
  **every** promised order.
* In one batch of at most 2n comparisons we can predict a basis with
  O(h² + √(nh⁵)) wrong bits. In particular h = o(n^(1/5)) gives
  vanishing error fraction.
* If flipping some pairs in each order can give the same supplied
  reference basis, the error improves to O(h + √(nh³)). This
  includes the row-first reference in the lattice construction.

All constructions are deterministic with free structural search.
For h = 0 every order has exactly the same pairing, by the two-order
argument below, and one batch solves exactly.

## Why three different partners are rare

For two orders P,Q, consider the labels with different, defined
partners. Choose a subsequence in the same
relative order in both, **using at most one endpoint of each pair
in either order**. Then its length is at most h. Without the
endpoint restriction the bound is 2h, since the two matchings
together form paths and even cycles. One colour class retains
at least half the subsequence.

Run the two lists of pairs and singletons from left to right,
tracking the union U of the two processed prefixes. Synchronise at
each chosen label x. Bring both lists just to the start of their
respective pairs containing x, then advance both pairs at once.
The endpoint restriction and the common relative order ensure
that no marked pair has already been consumed. Finish the lists.

Track the potential 2r(U) − |U|.

* An ordinary singleton step costs at most one unit of increase
  if it is a winner in its own order and zero otherwise.
* An ordinary pair cannot increase the potential. If both are
  fresh they add at most one rank. If one is already present it
  spans the other over U. These assertions persist above the
  original prefix by diminishing returns.
* At a synchronisation the fresh x has distinct partners y,z.
  If both are fresh the three add at most one rank. If either is
  already present, x and then both partners are spanned. In both
  cases the potential **drops by at least one**.

Let w_P,l_P be the numbers of singleton winners and losers in P,
and similarly for Q. At the end the potential is
2r(E)−n = w_P−l_P = w_Q−l_Q. Thus the number of synchronisations
is at most w_P + w_Q − (2r(E)−n) = l_P + w_Q ≤ h, using the
average of the two singleton counts in the last step.

Now consider three orders. On the labels with three different
partners take an independent set of at least a quarter of them
in the union of the three matchings, by greedy deletion of a
vertex and its at most three neighbours. Give each retained label
three numbers, one per pair of orders. Use the longest common
increasing subsequence ending at the label within the retained set.
Each number is between 1 and h. Two distinct labels occur in the
same relative order in at least two of the three orders, so that
coordinate strictly increases from the earlier to the later one.
The triples are distinct. This proves the 4h³ bound.

## A public graph working on every order

Write D = 4h³ and assume D ≤ n, since otherwise the empty graph
already meets the error bound. Start each label with its partner
in one arbitrary public order, if present. Allow just one further
choice per label. Consider the labels with **only the initial**
entry so far, excluding those unmatched initially.

Repeat t = ceil(√(n/D)) times. Find a public order maximising the
number of these remaining labels receiving a defined partner
different from the initial one. Assign those partners as second
choices and remove the corresponding labels from further rounds.
The maximum is nonincreasing and at most n labels are removed in
total. At the end every order differs from the initial choice
on at most n/t still unassigned labels with a defined partner.

Fix any actual order. For labels assigned at round j whose actual
partner is missing from the list, the initial order, round j and
actual order give three distinct partners. Thus at most D such
labels arise per round. Allow h more for initial singletons.
Keeping an edge only when **both** endpoints list it loses at
most

    b = h + tD + n/t

actual pairs. Indeed every lost pair has a failing endpoint.
The graph has degree at most two. No weights were inspected.

## Decoding without a reference

Ask all its edges and all pairs of neighbours of each vertex.
There are at most n of each. Guess any promised order Q consistent
with the replies, and use its greedy basis. Let P be the true order.
In either order at most h + 2b labels are outside the retained
actual pairs of that order.

Overlay the two matchings restricted to the graph. Shared edges
are isolated and their orientations are known. At any vertex x
with two different incident edges xy,xz, all three comparisons
are known. In one order x is consecutive to y and in the other
to z. Hence x lies between y and z in the common order of this
triple. Every nontrivial alternating path is therefore monotone
in both orders, and a cycle of distinct edges is impossible.
All its interior vertices have different partners, so the
two-order bound gives at most 2h interior vertices per path.
Every path endpoint is outside the retained pairs in at least
one order. Counting isolated vertices as exceptional too, the
number of potentially wrong bits is at most

    (2h+2)(h+2b).

A singleton component uses two missing incidences. This explains
why we charged both orders even if their unmatched sets overlap.

## A common reference saves a factor h

Suppose a fixed known basis B can be obtained on each order by
putting the B member first in some pivotal pairs. This means all
designated pairs cross B and the original singleton statuses
agree with B. On that reordered input each fundamental exchange
of B has its insider before its outsider. Swapping back disjoint
adjacent pairs reverses no other comparisons. Thus **every**
fundamental edge seen in the wrong direction must be an actual
flipped pair. Conversely every flipped pair is fundamental, since
flipping just that pair from the reference order gives another
basis. Compare just the fundamental edges of the public graph
and perform every indicated swap. This is a basis, and it differs
from the optimum in at most 2b bits.

There is also a sharper three-order bound here. On the row side B,
give each paired row its matched outside column. At a matched
column the assigned row comes last among its fundamental neighbours
in the reference order. For two assignments A,B' follow the A
edge from a row and then the B' edge backwards, until reaching
a missing edge. Start only where both are defined and different.
At each complete step the row moves earlier in A order and later
in B' order. The path ends at an A-unmatched row or B'-unmatched
column, at most h possibilities altogether. Two paths ending at
the same place are nested by uniqueness of predecessors. Therefore
their starting rows occur in opposite orders. Three endpoint
coordinates again distinguish the rows, now giving h³ without
thinning.

## Why give a label two choices?

In binary dimension r take aᵢ = eᵢ for 1 ≤ i ≤ r, together with
b₀ = e₁, bᵣ = eᵣ and bᵢ = eᵢ + eᵢ₊₁ for 0 < i < r.
Read the list

    b₀ a₁ b₁ a₂ b₂ ... aᵣ bᵣ

in either direction. In the forward direction the pairs are
(bᵢ₋₁,aᵢ), since the earlier pairs span the first i−1 coordinates.
Backwards they are (bᵢ,aᵢ), by the same argument from the other
end. Either orientation inside each pair is allowed. There is
only one singleton in either order. The two matchings are edge
disjoint, so a graph of maximum degree one misses at least half
the pairs on one of them. For r ≥ 2 put a₁ before b₁ in the
backward pair. Both now occur in the same order in the two
lists and have different partners. Taking h direct summands
in the same order attains the 2h subsequence bound.

This example concerns inclusion of the
actual edges in the graph. It does not lower bound other decoders.

## Scope and checks

For any fixed ε > 0 the first decoder gives exact expected linear
comparisons under the promise h ≤ n^(1/5−ε), and the second under
h ≤ n^(1/3−ε), by [single-mask repair](../repair/SAMPLE_POTENTIAL.md).
The repair can be adaptive and has no promise on its intermediate
minors. Neither theorem assumes a representation. A general
matroid order need have no pivotal pair at all. In particular
the method does not establish low cost for general inputs.

[PivotChain.lean](../../LinearMatroid/PivotChain.lean) proves the
rank charges and the final bound for a synchronised sweep.
[TripleSwitch.lean](../../LinearMatroid/TripleSwitch.lean) constructs
alternating trails for the common-reference case and checks the
three-coordinate injection and cardinality bound. The choice of
sweep, graph construction and decoding arguments above are written
proofs.
