# Resolving overlaps by the extremes of a connected antichain

[Local optima determine the global answer](ANTICHAIN_LIFT.md) even when maximal connected antichains overlap arbitrarily.

Given a known matroid and some comparison results, which collections
of labels can still compete **at the same time**? There is a useful
answer between the [possible-exchange graph](SWAP_COMPONENTS.md) and
a full description of every possible greedy run.

Two conclusions for minimum basis, with strict weights and free
unweighted work, are as follows.

* In any inclusion-maximal connected antichain the cheapest label
  must win and the dearest must lose, wherever the other labels go.
* Colour possible exchanges arbitrarily. If every connected antichain
  with edges of different colours has size at most k, then at most
  (k−1)n further comparisons split the problem into independent
  ordinary matroids, each with all its remaining edges of one colour.
  This permits overlapping groups, even with cycles of overlaps.

Here and below an antichain under discussion has at least two labels.
The second bound pays for the split. The local solves cost extra.

## What counts as connected

Let P be the known strict partial order. An ideal I is a possible
prefix. A label is available if it is outside I and all its required
predecessors are in I. Call I a context for A if every label of A is
available. This forces A to be an antichain. Write

    N(I,A) = (M/I)|A.

Call A connected if N(I,A) is connected in **some** context. We take
maximality over all such sets and all contexts. These tests use no
weights. Adding comparisons can only shrink the family, since each
new context already worked before.

Every connected A induces a clique of possible exchanges. Two of its
elements lie on a common circuit of N(I,A). Append the other circuit
members to I to make the pair parallel nonloops. Conversely each
possible exchange is itself a connected pair. Thus the graph is the
union of the cliques on maximal connected antichains. Graph cliques
alone would require only separate witnesses for their pairs.

## The same matroid in every context

**Lemma.** For maximal connected A, N(I,A) is identical in all
contexts I, including ones not initially assumed to give connectivity.

Consider neighbouring contexts I and I+y. All of A+y is available
at I. If either local matroid on A is connected, the elements of A
belong to one component of N(I,A+y), since neither deleting nor
contracting y can merge components. Maximality now forces y to be
a separate component. Deletion and contraction therefore agree on
A. This proves equality and propagates connectivity in both directions.

Any two contexts can be joined by single steps through their union.
Add missing labels in a legal order. Every intermediate ideal still
excludes A and contains all its predecessors. Starting at the
witness context proves the lemma.

In fact it suffices to exclude connected extensions by *one* label
in any context. This weaker test can also be used by the algorithm.

## Taking an extreme

Suppose x is cheapest in A and J is its true cheaper prefix. For a
witness context I the union I ∪ J is a context, since J avoids A.
The local matroid there is connected, so x is a nonloop. It raises
rank over I ∪ J, hence over J.

For the dearest x the intersection I ∩ J is a context. Indeed J
contains all other members of A and all predecessors of x, hence
all predecessors of A. In the local matroid x is not a coloop.
Thus (I ∩ J) ∪ (A−x) spans x, and so does J.

In particular a single minimum query certifies a winner. Keep all
labels in the matroid and just add the comparisons. The winner has
no remaining possible exchange since no adjacent swap can change
its membership. The maximum rule works in the same way for a loser.

The extreme guarantee does not cover the whole local solution.
For example take the uniform rank-two matroid on a,b,c,d with
only a < d known. The triple a,b,c is maximal connected. In order
a,d,b,c its local winner b loses globally.

## Separating colours

Give each unordered possible exchange a fixed colour. Suppose every
mixed connected antichain has size at most k ≥ 2. Whenever one
exists, extend it to an inclusion-maximal connected antichain.
The extension stays mixed, so the size bound still holds, even
after further comparisons. Find its cheapest label in at most k−1
comparisons. This isolates a previously nonisolated vertex. Repeat
at most n times.

Why can't two colours still meet at a label x? Use the
[local form of the link theorem](SWAP_LINK.md#following-one-rank-increment).
Follow the rank increment of x while adding other available labels.
The possible labels that drop it from one to zero are its partners.
They are linked by changes of dropping partner under consecutive
swaps. For a change between y and z there is a prefix where x,y,z
are available together. The local restriction is three parallel
nonloops or a three-element circuit. In either case it is connected,
so xy and xz have the same colour. The colour is constant on the
link, hence throughout each nontrivial component.

Use the [component construction](SWAP_COMPONENTS.md) to solve these
components as disjoint ordinary matroids. They need not be minors.
Only the directions of pairs actually queried were used. In
particular one can colour by the equivalence relation generated by
putting all pairs of each connected antichain larger than k together.
The equivalence classes join through shared **pairs**. Sharing just
a vertex incurs no forced identification.

## An overlapping cover bound

Suppose every possible exchange lies inside at least one public
group of size at most s. Each label occurs in at most d groups,
and two different groups intersect in at most b labels. Take
d,b ≥ 1. Then deterministic splitting into pieces of size at most s
costs O(nd²b) comparisons. The total exact expected cost is

    O(n (d²b + H(s) log₂(2H(s)))),    H(s) = 1 + log* s,

using the [ordinary solver](../general/FUTURE_TREES.md).

First compare all pairs belonging to multiple groups. Per label at
most binom(d,2)(b−1) other labels qualify. Each surviving edge now
has a unique group colour. A mixed clique K is contained in no
one group. Fix x in K. The at most d groups containing x cover K.
For each such group U pick z in K outside U. Every member of K ∩ U
shares a group with z. Each of those at most d groups meets U in
at most b labels, so |K ∩ U| ≤ db. Hence |K| ≤ d²b. Apply colour
separation with k = max(2,d²b). All endpoints of a component's
edges now lie in its one group.

For example, suppose labels are edges of a simple graph and possible
exchanges require a shared endpoint. Use one group per graph vertex.
Every mixed clique is a triangle, so at most 2n comparisons suffice
to reduce to pieces inside single stars, independent of graph degree.
The graph may be dense and have many triangles. There is no need to
query an edge from every initial triangle.

## What remains

The theorem is conditional on a useful cover or colouring. At the
empty transcript a connected matroid has the entire ground set as
a connected antichain. Its two extremes alone give no linear rate.
A useful target for preliminary comparisons is to break up **large
simultaneously connected sets**, allowing arbitrarily many mixed
triangles and other bounded overlaps to survive.

[Lean](../../LinearMatroid/ConnectedAntichain.lean) proves invariance
of all local greedy tests, the two extreme rules, connectivity of
partner-changing triples and the incident-edge colour implication.
It uses connectivity of the local exchange graph and a supplied
reverse linear extension. The counting and assembly into the solver
are written arguments. [The checker](../../scripts/check_maximal_antichain.py)
uses rank tables and enumerated linear extensions on binary examples.
