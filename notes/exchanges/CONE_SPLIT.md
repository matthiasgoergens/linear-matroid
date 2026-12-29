# What a failed basis verification can separate

[Repair on a cover](../repair/COVER_REPAIR.md) charges only matching endpoints
and allows the comparison cover to be chosen in hindsight.

Minimise with a public tie break. The known comparison order is P,
and W meets every [possible exchange](SWAP_COMPONENTS.md). Write
m = |W|. Give the verifier any basis B realised by a P-extension,
for instance the greedy answer on a public extension. Structural
work is free.

**Result.** In expected O(m) comparisons we can split the problem
into independent blocks by reading only the keys of a certificate
of size at most 2m. Write kᵢ for the number of cover labels in
each nonsingleton block. Including the work to finish gives

    O(m + Σᵢ kᵢ log₂(2+kᵢ))

expected comparisons. The kᵢ are determined by the input order
and the chosen forecast, independently of the algorithm's coins.
In particular bounded kᵢ suffice even with arbitrarily many labels
outside W. The blocks must include the effect of outside labels.
Ignoring them leaves a problem as general as the original one,
even with certificate components of size three.

## Algorithm

Use the [certificate construction](CELL_STARS.md). Add to P the
fundamental arcs x → y for x in B, y outside B, B−x+y a basis.
Write Z for the transitive closure. Let S consist of W and the
endpoints of the Hasse edges of Z absent from P. Thus |S| ≤ 2m.
Write ≤P for the reflexive order.

1. On S consider all pairs s in B and t outside B with s → t
   in Z. Include transitive pairs. A pair is active if t is cheaper
   than s. Find a spanning forest of the active graph by the
   [active comparison algorithm](../batches/ACTIVE_SPAN.md)
   with a graphic auxiliary matroid. The rank is at most |S|,
   so this costs expected O(m). Keep the comparison transcript.
2. Start with the forest components and singletons elsewhere.
   For every **nonisolated** s in B attach all x in B outside S
   with x ≤P s. For every nonisolated t outside B attach all y
   outside B and S with t ≤P y. Merge on overlaps. These two
   kinds of predecessor and successor sets are the cones.
3. For each resulting block A solve the minor obtained by contracting
   B−A and restricting to A. Take the union. Singletons keep their
   predicted bit. The comparison bound below gives a second way
   to finish using W.

A spanning forest suffices because the cone at an endpoint is
the same regardless of which active edge touches it. This is
why an arbitrarily large cone costs nothing to attach.

## Why the blocks work

Suppose x → y is an improving fundamental arc, so y is cheaper.
Follow a Hasse path in Z from x to y. At least one edge is new.
Let s be the tail of the first new edge and t the head of the last.
Every new edge is fundamental, so s belongs to B and t does not.
We have

    x ≤P s →Z t ≤P y.

If x is itself in S, replace s by x. Likewise replace t by y
when y is in S. The displayed relation persists. In actual order
t is cheaper than s, so they are in one active component. Both
x and y belong to its enlarged block. Thus no improving fundamental
arc crosses blocks. The [improving cut lemma](IMPROVING_CUTS.md)
gives step 3. In particular every isolated core label keeps its bit.

For the cost, let Q be P strengthened by the comparisons actually
made. Every extension of Q gives the same forest on replay with
the same coins, hence the same blocks. Two such orders differing
by a single adjacent swap across blocks agree within every block.
Step 3 gives identical answers. Thus **every possible exchange
under Q is internal to a block**. This argument avoids assuming
that an arbitrary contraction preserves the original cover.

Sort W within each block. All remaining possible exchanges now
run between W and its complement. The [neighbour property](SWAP_SHORE.md)
says that the neighbours of a vertex are connected within its
neighbourhood, so this bipartite graph is a matching. Compare
its edges (at most m) and take any extension. This proves the
bound. One can alternatively solve the actual [exchange components](SWAP_COMPONENTS.md)
using the [two extreme orders](FREE_SHORE.md) when that is cheaper.

## Progress before merging, even when the split fails

**Theorem.** If the active graph on S has i isolated vertices and
c nonsingleton components, expected O(m) comparisons certify at least
i+2c distinct decisions, including at least c changes in each direction
from B. The algorithm need not find the components. This bound uses
the graph **before** joining cones.

For every s in B ∩ S take the cheapest t in S−B with s → t in Z,
skipping empty rows. If t precedes s, **t wins**. Dually for every
t in S−B take the latest such s and if t precedes s, **s loses**.
In the dual reverse the priority order, complement the basis and
transpose Z. Use two [batches of set extrema](../../THEORY.md#verification-and-sampling)
on at most 2m keys, then test the reported pairs. The same tests
identify all isolated vertices, whose bits were proved fixed above.

To see why the row rule works, walk a Hasse path from s to t.
Look for the first step entering the actual prefix through t.
It must be a new edge a → b since old edges go forward. Its head b
is a reachable core target, so minimality forces b = t. In particular
a is later than t and t can replace a.

No cheaper y can replace a. Otherwise follow a Hasse path from a
to y and take its first step into the prefix strictly before t.
Again it is a new edge. Its head is a core target reachable from s
via a, strictly earlier than t, a contradiction. Consequently t is
the minimum of the fundamental cocircuit of a and wins. This argument
allows s → t itself to be a transitive comparison with no exchange.

Every nontrivial component supplies a successful row and column,
and the resulting endpoints stay in that component. Deduplicate
within each direction. Contract certified winners and delete certified
losers. If every active component has size at most D ≥ 2 this settles
at least 2|S|/D labels. For a global linear bound by geometric shrinkage
one would still need a repeatable way to obtain enough distinct
certificates on each residual instance. Even a balanced uniform
matroid with empty P and all nonbasis labels first can give a single
complete bipartite active graph and just two distinct extrema.

## A seven-label obstruction

Over the binary field take basis w₁,b₁,w₂,b₂, triangles
tᵢ = wᵢ+bᵢ, and z = w₁+w₂. Require both tᵢ before z.
Use the basis as W and forecast B. The only new Hasse edges
are wᵢ,bᵢ → tᵢ. The comparisons wᵢ → z are redundant.
In the order

    t₁ t₂ z  w₁ w₂  b₁ b₂

the two active stars are disjoint. Yet swapping the adjacent w's
changes the winner because they are parallel nonloops after the
first three labels. Both successor cones contain z.

## Any matroid can hide behind these stars

Take any matroid N on d labels wᵢ, of corank k. Add k labels Z₀
and on these d+k labels use rank

    h(A) = min(|A|, k + r_N(A ∩ W₀)),       W₀ = {wᵢ}.

This is the [Higgs lift](../structure/QUOTIENTS.md) from N with
k loops towards the free matroid. Directly, the marginal of a fresh
label is one if the nullity in the loop extension is below k or
the N marginal is one. Both tests are downward closed. W₀ is a basis
since nullity there is k. Contracting Z₀ restores N.

For each i put a parallel copy of wᵢ in series with a fresh label,
calling the resulting pair bᵢ,tᵢ. Equivalently add a triangle along
wᵢ. The first member of each pair contributes one freely and the
second acts as wᵢ. Explicitly for any set A the rank is

    |{i : A meets {bᵢ,tᵢ}}| + h((A ∩ (W₀ ∪ Z₀)) ∪ {wᵢ : bᵢ,tᵢ both in A}).

This also verifies the construction without representation assumptions.
The argument of h grows monotonically. A fresh pair member's marginal
starts at one and then becomes the marginal of wᵢ, possibly zero
if it is already present. Other marginals are inherited from h.

Set W = B = W₀ ∪ {bᵢ}. Require every tᵢ before the chain Z₀,
with no other requirements. W is a cover. Outside W only two
t's could swap, and before either, no chain label can be present.
On that restriction the triangles are independent of one another.
B is realised by putting it first. Each tᵢ has support wᵢ,bᵢ,
and chain labels have support contained in W₀. All arcs to the
chain follow via tᵢ, so S consists exactly of the d triples.

Now put all t's first, then the chain, then W₀ in **any** hidden
order, then all b's. The active partition is always d stars of
size three. The rank after adding any subset D of W₀ to the first
two groups is d+k+r_N(D). Thus the w decisions solve N exactly.
Every comparison except between w's can be answered publicly.
The construction uses 3d+k labels. This is a reduction concerning
solving the whole problem from the partition alone. The extrema
rule still certifies each tᵢ and the later of wᵢ,bᵢ, leaving the
hidden minor on the w labels after the chain is contracted. A particular forest
algorithm may also learn useful comparisons in its transcript.

## Checks

[Lean](../../LinearMatroid/ConeSplit.lean) checks path compression,
the endpoint replacement, localisation at a prefix, and lifting
a local winner using the support and grouping hypotheses. It also
checks the prefix crossing argument and the row rule through the
greedy rank test given the fundamental exchange interface. The cost
analysis and the obstruction above are written proofs.
[Small tests](../../scripts/check_cell_stars.py) enumerate legal orders
and check block solutions and adjacent swaps even when only the
active partition is retained. The [construction check](../../scripts/check_cone_bridge.py)
exhausts labelled N of sizes one through three.
