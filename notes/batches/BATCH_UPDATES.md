# How a selection changes the possible batches

Suppose we can afford a linear selection on a set S. Which answers
would still allow an independent batch to take basis A to basis B?
One directed graph per surviving ordered pair answers this question.
After the answer arrives, we can update that same graph by adding
one complete bipartite relation. The graph works for the next query
too, even if we choose S adaptively.

## What to maintain

Use the [batch test](BATCH_GRAPH.md). Comparisons P point from cheap
to dear, and E(A) points from each winner to the outsiders it can
exchange with. For each ordered pair of bases with acyclic

    J = P ∪ E(A) ∪ (P followed by E(B))

keep the reflexive relation

    T(y) = {y} ∪ {z | y → z in E(B)}
    F(y,x) iff some z in T(y) reaches x in J, allowing zero steps.

Initially, with P empty, take at most one B exchange followed by at
most one A exchange. Indeed, two successive A exchanges are impossible
in E(A) since all arcs leave A.

**Split rule.** Learn that every label in L is cheaper than every
label in U. Discard the record exactly when F contains an arc from
U to L. Otherwise add to F all arcs from

    {a | some l in L satisfies F(a,l)}
 to {b | some u in U satisfies F(u,b)}.

Both sets use the pre-update relation. This rule charges no additional
weight comparisons. There can be exponentially many records.

**Proof.** The new arcs of J are exactly those contributed by the
rectangle L × T(U), where T(U) is the union of the target sets.
Any walk using new arcs can jump directly from the tail of its
first new arc to the head of its last. A cycle exists precisely when
an old path leads from T(U) back to L, which is the discard test.
For a surviving pair, a new walk from T(a) to b therefore consists
of an old path to L, one jump, and an old path from T(U) to b.
This gives the update. Closing P under transitivity makes no
difference, since each implied comparison and its composition with
a B exchange already give paths in J.

[Lean](../../LinearMatroid/BatchUpdates.lean) proves the shortcut, acyclicity
test and update for arbitrary relations. The [checker](../../scripts/check_batch_updates.py)
recomputes J after adaptive splits on small binary and uniform examples.

## Choosing a query

* Comparing x,y kills a record for both outcomes exactly when both
  arcs are present between x and y.
* The possible maximum replies in S are the sinks of F restricted
  to S, ignoring loops. Minimum replies are the sources. Thus a
  maximum query kills the record for every reply iff every member
  has a distinct successor in S.
* The possible sets of the k cheapest labels of S are exactly the
  size-k predecessor-closed subsets of F restricted to S. In
  particular every strongly connected component must stay together.
  For the whole ground set these components are exactly those of
  P ∪ E(A) ∪ E(B), since its reachability equals that of F.

These statements concern only the answer. We can also keep any
internal comparisons made by the selection routine.

**Restrict before taking closure.** In the uniform rank-two matroid
on four labels with P empty, take A and B complementary. Every
cross pair has both arcs, so F is strongly connected. Yet the two
members of A have no arcs between them. Comparing them either way
preserves this record. Closing F first would incorrectly kill it.

Here is one way to test an adaptive strategy with free structural
work. Keep only records of gain above a target t. For each proposed
query compute the largest number of records admitting any one
answer. For a comparison this is the total minus the smaller of
the two directional arc counts. If we can always reduce the count
by a factor of at least 2^(c k) for a query costing k comparisons,
for fixed c > 0, then (2n+1)/c comparisons suffice, since initially
there are at most 4^n records. This is a sufficient condition only.
An extreme example of its limitation is a list of disjoint individual
exchange ambiguities, where resolving just one per step can be cheap.

## Why sorting anchors alone fails on cubic expanders

Let δ be the maximum distance |B ∖ A| between bases. If all comparisons
touch only a set H of m labels (both endpoints in H), then

    D ≥ δ(M delete H) ≥ δ(M) − m.

Put the untouched labels first, with H last in any consistent order.
Any two bases of the restriction can occur before and after a single
batch. Start with the first basis cheapest and advance the second
basis to the front, leaving H alone. Greedy completes both using the
same tail since both span the untouched set. For the second inequality,
delete one element at a time. If it is a coloop both bases lose it.
Otherwise restore each affected basis by adding one label. If only
one was affected, at most one new common label appears. If both were
affected, one common label disappeared and at most two appeared.

In a connected simple cubic graph with v vertices and n = 3v/2 edges,
fix a spanning tree A. The n−v+1 edges outside A have maximum degree
two and thus form paths and cycles. Keep a forest of at least two
thirds of these edges and extend it to a spanning tree B. Hence
δ ≥ 2(n−v+1)/3. Even fully sorting o(n) anchors leaves linear D,
irrespective of expansion. From an empty transcript, the predecessor
queries of [unsorted anchors](../packets/UNSORTED_ANCHORS.md) have at most one
candidate each, so they contribute no further comparisons. That
method needs an earlier preparation involving many more labels.
