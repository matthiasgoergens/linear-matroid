# Finding all exact ordered splits without guessing the reference

[Five references](../prediction/PAID_BOX.md) use paid samples in arbitrary contractions and allow exact agreement on every common tight set after comparisons.

[Choosing one listed pair](../lower-bounds/PLANTED_SPLIT.md) can have
sorting cost even with a short menu. Here is what we gain by letting
the reference depend on the unknown completion of the comparisons.

**Theorem.** Given a partial order P of strict comparisons on a
matroid M, compute the following directed graph without any more
weight comparisons.

1. Run greedy on **one arbitrary linear extension** to get B.
   Draw b → x for every exchange B−b+x.
2. Add both directions of every [possible swap](SWAP_COMPONENTS.md).
   These are the pairs that can be simultaneously available after
   a comparison ideal and become parallel nonloops over that ideal.

A set F is saturated by the optimum on **every** compatible order
exactly when no arc enters F. Thus the strongly connected components
in any topological order give a finest ordered partition into ordinary
minor slices whose local optima always give the global optimum.
The list of admissible prefixes is independent of the chosen B.

This is a face of the original matroid. The partition can be finer
than the [ordered decomposition by comparison ideals](../../paper/components.tex)
because a prefix need not respect the comparisons. That decomposition
uses all precedence arcs in step 1. Here one uses fundamental exchanges.
It can also be coarser than the undirected possible-swap components,
which allow factors that need not be ordinary slices.

## Proof

Saturation means |B ∩ F| = r(F). For the chosen B, this is equivalent
to absence of incoming fundamental exchanges. Indeed an outsider in
F is spanned by the basis members of F precisely when its fundamental
support is contained in F. If some possible swap crosses F, the two
adjacent orders change the winner count in F by one. So saturation
cannot hold everywhere. Conversely, without any such swap, the count
is constant along adjacent swaps of incomparable labels, and these
connect all linear extensions. This proves the criterion.

An ordered partition gives the direct sum of the restrictions to
each part after contracting earlier parts. Its bases are precisely
the bases saturating all block prefixes. If the true optimum belongs
to that face, it also optimises on the face, and the converse is
immediate for equality of answers. Thus every valid ordered split
keeps each strong component intact and every topological order works.
For a strict refinement over precedence arcs, take parallel pairs
aᵢ,bᵢ in a direct sum and know only aᵢ < bᵢ₊₁ cyclically. Each pair
can flip. The precedence version has one component, while the new
graph keeps the pairs separate. The [wheel](../../paper/components.tex)
also gives the opposite comparison with undirected swaps. Take all
spokes as B. The fundamental arcs include the cyclic precedence
arcs, so the new graph has just one strong component there.

## A relaxation of the public split search

For a proposed ordered partition Π define e(Π) to be the minimum
size of a set C whose labels can be forced in or out, consistently
with **some** basis on the face, so that the residual optimum on
every extension respects the residual flag. Use the induced order
on the remaining labels, retaining transitive comparisons. Restrict
the blocks to the remaining labels, skipping empty blocks. This is
an unweighted search by the theorem on the residual minor. Check
consistency with the face before testing the residual graph.

The residual flag describes exactly the old face with those decisions
forced. To see this, let I be the prescribed winners. At each prefix F
the residual rank on the remaining prefix is at most r(F)−|I ∩ F|
by adding the contracted labels outside F one at a time. The
consistent basis attains that bound, so equality holds.

This gives two useful guarantees.

* The ordinary unconstrained slice optima miss at most e(Π) true
  winners for every compatible order. Force the same decisions in
  M and its face. The lifted answers then agree. Alternatively,
  use the cover argument below separately on each order.
* This cost is at most the smallest cover of all **uncertified**
  crossing exchanges at any one prefix-saturating reference.
  Indeed force the cover to that reference. At the induced basis
  the residual exchanges are precisely the surviving exchanges.
  None crossing the partition can improve, on any completion.
  [Improving cuts](IMPROVING_CUTS.md) gives equality of the residual
  optimum with the sliced answer. The projection at a face basis
  is exactly the ordered slice, since earlier basis members span
  the earlier blocks and later members add full rank over this prefix.

For the first guarantee in the other direction, fix the actual order
and use its common forced answer as reference after lifting. No
improving exchange can avoid C, since it would improve that forced
answer. Thus C is a crossing cover at this particular reference,
which suffices by improving cuts. For **one fully known order** the
two minima coincide. The saving comes from allowing a different
reference on each completion with common forced decisions.

Consequently in [future trees](../general/FUTURE_TREES.md#5-choose-the-public-split)
one may replace the crossing-cover term by e(Π), retaining the
trigger charge. Apply the test to the ordered closed blocks and
the terminal remainder before deleting triggers. The old hidden
witness upper bound still holds. The public output is the same
kind of basis and the same distance bound pays for mask changes.
The new rule needs no comparisons of its own. This improves the
available certificates without changing the proved general rate.

## A linear gap on one transcript, uniformly over all references

The difference persists even if the fixed-reference method chooses
both its basis and its partition freely. Here is a connected graphic
matroid with N labels and O(N) given comparisons. The new method
leaves only pairs and singletons. At **every** reference and
**every** partition into blocks of size at most a fixed positive
fraction of N, the uncertified crossing exchanges need a cover
of size Ω(N). This concerns what the given comparisons certify.
A further linear number of comparisons can solve the example.

Take m divisible by eight. Use a simple graph D on m vertices
with at most 256m edges and an edge between every two disjoint
m/8-subsets. For existence sample 256m ordered pairs independently.
A fixed pair of subsets is missed in the specified direction with
probability at most exp(−4m), and there are at most 3^m choices.
Drop loops and duplicates. Add a path through all vertices if needed
for connectivity, giving at most 257m edges.

Add a root with two parallel spokes aᵢ,bᵢ to each vertex i.
Replace each ij of D by four parallel rim edges, one per choice of
spokes u at i and v at j. The only comparisons put u and v before
their designated rim edge. Hence no rim edge can win, since its
two spokes already span it. The answer takes the cheaper spoke in
each pair. Every pair can flip independently by putting all spokes
first. The matroid is connected by the triangles and parallel pairs.
Here 2m ≤ N ≤ 1030m. Pair blocks followed by rim singletons are
an exact flag. In fact they are the strong components, using a
spoke basis.

Now choose **any** spanning tree B, any partition of maximum part
size m/4, and any cover C of its uncertified crossing exchanges.
Call a vertex i damaged if a spoke at i belongs to C or the entire
tree path Sᵢ from the root to i belongs to C. The latter condition
affects at most |C| vertices by the distinct final edges in the
rooted tree. Thus at most 2|C| vertices are damaged.

At an undamaged vertex pick a nontree spoke. It has no known
predecessor. All its exchanges with Sᵢ outside C must therefore
be internal. Colour i by its partition block, which contains all
of Sᵢ outside C. No colour occurs more than m/4 times by the
distinct nontree spokes.

If two undamaged neighbours i,j have different colours, the surviving
parts of their paths are nonempty and disjoint. Look at the rim edge
designated by the two chosen **nontree** spokes. The tree path
between i and j is Sᵢ △ Sⱼ. It has surviving members of both colours.
The designated rim cannot itself be a tree edge, and neither of its
known predecessors belongs to the tree. So unless the rim belongs
to C it must share a block with both colours, impossible. Different
such links charge different members of C.

Remove one endpoint per charged link and all damaged vertices.
If |C| < m/8, more than 5m/8 vertices remain with no edges between
colours. Collect whole colours until at least m/8 vertices are
obtained. Fewer than 3m/8 were collected, so at least m/8 remain
outside. This contradicts the defining property of D.

## Verification boundary

[Lean](../../LinearMatroid/FaceComponents.lean) proves invariance
of the projected winner count from the no-swap hypothesis, transfer
of tightness from one complete scan, and the two-colour path argument.
The graph constructions, exchange characterisation, forcing argument
and substitution into the recursive analysis are written proofs.

[Exhaustive check](../../scripts/check_face_components.py) covers
all 67 binary rank tables on four labels, all 219 labelled partial
orders and every nonempty proper first block. There were 297,584
prefix checks counting each possible choice of initial greedy basis.
In 24 exact splits no single reference certified the split with zero
cover. On all 83,312 nonexact splits the actual worst loss was at
most the forcing cost, which at this size equalled the best fixed
cover cost on those nonexact splits.
