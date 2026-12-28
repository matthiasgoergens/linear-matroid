# A spanning forest with many copies of a weight

**[Individual filtering](../batches/OCCURRENCE_FILTER.md).** The new filter
identifies the actual winning occurrences under single-label
restorations for any matroid in expected O(n+r) comparisons.

**[Repeated-key prediction and repair](../batches/LABEL_SQUARE.md).** Fixed-height
laminar quotas take expected O(n+r) comparisons on n keys and rank r
with arbitrarily many occurrences. The repair reduction applies to
any matroid given a sufficiently accurate basis predictor.

**Update.** [Batched selection](../batches/BATCH_SELECTION.md) gives expected
O(n log(2+r/n)) comparisons for partition matroids with repeated
labels, even when the occurrence count is arbitrarily large.

Let a multigraph on v vertices have n labels. Every edge carries
one label, and the order of those n labels is hidden. Edges with
the same label have the same weight. Use a public order of edge
identities to break ties within each label. We want the **actual
edges** of the canonical minimum spanning forest.

**Theorem.** Expected O(n + v) weight comparisons suffice on every
input, with no dependence on the number of edges. More precisely
the bound is O(n + r) where r is the graphic rank. This is a
comparison bound. Even reading the graph can take much longer.

For example, specify an arbitrary subset of labels on each vertex
pair and use its minimum as that edge's weight. The whole forest
can be found within this bound. Evaluating all those minima first
can force sorting, since the vertex pairs might ask about all pairs
of labels. The forest need never disclose them.

The proof uses [shared extrema](../../THEORY.md#verification-and-sampling)
and the contraction and sampling strategy of
[Karger, Klein and Tarjan](https://doi.org/10.1145/201019.201022).
The sampling unit matters. Scanning all edge occurrences or asking
one path maximum per edge would lose the bound.

## Filter whole labels in any matroid

Write E for the occurrences, M for any matroid on E and Eₓ for
all occurrences of label x. Sample labels independently with
probability 1/2, including the entire block when its coin succeeds.
Recursively find the optimum F of the sampled restriction.

For each label x let Aₓ be the union of all **strictly cheaper**
sampled blocks. Keep all occurrences of x exactly if

    r(Aₓ ∪ Eₓ) > r(Aₓ).

1. A true greedy winner has every member of Aₓ before it. Its
   selection implies the test passes by diminishing returns, even
   if some earlier occurrences of its own label also precede it.
   Restricting to the retained blocks therefore preserves the
   canonical optimum.
2. The test is independent of x's coin. Among sampled labels it
   passes precisely for the labels appearing in F, by greedy's
   prefix rank identity. If K is the retained label set, then

       E |K| = 2 E |{labels in F}| ≤ 2 rank(M).

   Neither the expected number of retained occurrences nor the
   number of occurrences sharing one label has to be small.

### One threshold per label

A label with an occurrence outside the span of F automatically
passes. Otherwise each of its occurrences e has a unique minimal
support in F spanning e. This is the fundamental circuit minus e
for a nonbasis nonloop, the singleton {e} for a member of F and
the empty set for a loop. A subset of F spans e iff it contains
this support. Take the union of the supports for the whole label.

Greedy spans each sampled prefix using precisely the corresponding
prefix of F. Thus the label fails iff **every** member of its union
has label strictly cheaper than x. An empty union fails. Use one
maximum of labels per nonempty union and compare to x, retaining
on equality. All supports and unions are unweighted once F is known.
For graphs take the union of the forest paths of that label's edges,
unless an edge already joins different forest components.

This costs O(n) expected comparisons in one batch on at most n keys
and n sets, plus a scan. When lifting any set query from labels to
occurrences, break same-label ties locally before or after the query.

## Two contraction rounds pay for both children

In each round of Borůvka, every nonisolated vertex takes its cheapest
incident nonloop under the full tie rule. These are certified forest
edges by the cut property. Take their union, contract it and remove
loops. Every nontrivial connected component on s vertices leaves at
most s/2 vertices, so its rank drops from s−1 to at most (s−1)/2.
There are at most 2r active vertices, hence each round takes expected
O(n+r) comparisons with shared minima. Stop at rank zero.

After two rounds the residual rank a is at most r/4. Now use the
filter. The first recursive call solves the sample. The second
solves the retained restriction of the **same residual matroid**.
The sample forest is provisional and is never contracted. Return
the second answer together with the certified edges.

Charge potential n+2r. Conditional on the current instance, each
child has rank at most a, and their expected label counts are at
most n/2 and 2a. Total expected child potential is at most

    n/2 + 6a ≤ n/2 + 3r/2 ≤ (3/4)(n+2r).

Both calls strictly lower positive rank, even if the sample includes
every label. The geometric sum proves the claimed bound.

## What is special to graphs?

Only the rank reduction. More generally, take a minor-closed class
with a procedure on occurrences labelled by n keys. Suppose it
certifies and contracts at least a fixed positive fraction of rank
using expected O(n+r) comparisons on every input. A constant number
of rounds leaves at most r/4 rank. Everything else above applies
unchanged. Sufficient unweighted data are O(r) sets, each the
complement of a flat, whose minima have Ω(r) distinct **occurrences**
on every order. Each such minimum raises rank over its predecessors.

For instance, every minor of a [frame matrix](../structure/MINORS.md) over any
field has a representation with at most two nonzeros per column.
Keep r independent rows. Nominate the cheapest nonzero column per
row. Its coordinate separates it from all cheaper columns, so it
wins. Each occurrence serves at most two rows and at least r/2
distinct winners are certified. This gives the same O(n+r) bound
with repeated labels. Use reversed order including the reversed tie
rule for dual frames, paying for corank instead of rank. A direct
sum also allows many separate instances to share the same n keys,
paying for their ranks in aggregate. For general matroids the rank
reduction remains open even with one occurrence per label.

## Consequences for splitting columns

Both forests in the [terminal graph algorithm](SPLIT_FOREST.md)
now cost O(n+v) expected comparisons in total, by reversing the order
and using a common edge tie rule. Arbitrarily many parallel or repeated
edges are allowed. On a binary table with u distinct splits and
d-degenerate crossing graph, use v ≤ 1 + u 2^d. This drops the factor
d+1 from the graph term. More generally one can charge for just the
number of cliques of the crossing graph, including singletons and the
empty clique.

The earlier distance obstruction survives even this improvement.
If a fixed sound graph needs distance D between terminals, discard
components with fewer than two terminals and use a spanning tree per
remaining component in the tour argument. It has at most v edges.
At most 2v/D reports are possible on any order. The next question is
what happens if the graph depends on a comparison transcript.

## Checks

[Lean](../../LinearMatroid/LabelFilter.lean) proves the block rank criterion,
survival of a winning occurrence, the fair-coin bound on the retained
label count and the child potential inequality given the rank drop.
The support implementation, contractions and algorithmic induction
are mathematical arguments above. The [reference implementation](../../scripts/check_label_forest.py)
uses scans in place of batched extrema and checks against Kruskal.
