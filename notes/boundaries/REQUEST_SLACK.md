# Pair requests with extra rank

The [all-pairs chain obstruction](SHIELD_MARGIN.md) has a sparse
version with a matching worst-case comparison bound even just above
the threshold for zero comparisons.

Fix integers b ≥ 2 and q ≥ 1. Take u = bq spokes and at most
g = u(b−1)/2 requests for pairs of distinct spokes. Write m for
the actual number of requests. Each request is a fresh vertex
joined to both endpoints by marks, each following its own spoke.
Compare only spokes. Allow a common shield of rank m + u − k,
for any integer 0 ≤ k ≤ u. This leaves at least k nonroot
components. The worst-case expected comparison cost over these
graphs and strict orders is

| Required k | Cost |
|---|---|
| 0 through q | 0 |
| q through 2q | Θ(k−q) |
| 2q through u | Θ(k log₂(k/q)) |

In particular, the obstruction need not use quadratically many
requests. At k = u the bound is Θ(u log b) for any of these b.
The total number of input edges on the hard examples is ub, so
this does not refute linear comparisons in the whole input.

## Upper bounds

Think of the requests as edges of a graph on u vertices. Choose k
vertices T for free, contract all other spokes, and attach each
request incident to a contracted endpoint to such an endpoint.
For edges induced by T find the earlier endpoint and attach there.
The same path test as in the all-pairs proof gives a shield within
budget. We can simply compare all induced edges when sparse.

**First q.** We need an independent set I of size q with O(u)
edges out of it. Remove the h vertices of original degree above
4b. This deletes at least 2bh edges by counting incidences, and
h < u/4. On the remaining l = u−h vertices the sum of closed
neighbourhood sizes is at most

    l + 2g − 4bh ≤ b(u−2h) ≤ b l²/u.

In a random ordering among these l vertices, those preceding all
their remaining neighbours form an independent set of expected
size at least l² divided by this sum, by Cauchy–Schwarz. This
is at least q. Choose q such vertices by structural search.
Their original degrees sum to at most 4bq = 4u. Any subset of I
can be retained without comparisons.

**Next q.** Add t = k−q vertices from the complement of I.
For a uniform t-subset the expected number of induced edges
crossing from I is at most 4ut/(u−q) ≤ 8t. The expected number
internal to the addition is at most

    g (t/(u−q))² ≤ 2bt²/u ≤ 2t.

Select a set attaining at most the combined bound by structural
search. Comparing the induced edges costs at most 10t.

**Larger k.** Retain a k-subset inducing at most g(k/u)² edges,
again by averaging. Apply [set minima](../batches/SPARSE_MAXIMA.md) on those
k keys for all induced pairs. This costs expected

    O(k log₂(2 + gk/u²)) = O(k log₂(k/q))

when k ≥ 2q. This last argument also works for arbitrary requests
of size at least two, counting one request per subset regardless
of size. Only requests entirely contained in T need a minimum.

## A matching family

Use q disjoint cliques of size b as the pair graph. A nonroot
component of a shield cannot meet different cliques because every
path between cliques uses the root. Within each clique the
[chain argument](SHIELD_MARGIN.md) forces a known chain of length
at least its number of nonroot components. This uses the restriction
of the **transitively closed** transcript, so comparisons through
another clique are allowed.

An alternative proof assigns to each spoke the length minus one
of a longest known chain ending there within its clique. In each
nonroot component choose a spoke of least such height. Two chosen
spokes in the same clique cannot have equal height. Their request
attaches to one component, so the chosen spoke in the other must
have a known predecessor in the first. That predecessor has strictly
lower height, contradicting minimality if the two heights agree.
[ShieldChain.lean](../../LinearMatroid/ShieldChain.lean) verifies this
injection and component bound given the cross-component predecessor
condition, height function and minimisers. The graphic translation
and comparison bounds are written proofs.

At a leaf choose chains of lengths k₁,…,k_q summing to k, trimming
as necessary. Under uniform random order the probability of the
leaf is at most 1/∏ kᵢ! because the selected chains are disjoint.
Their choice may depend on the leaf. The product is smallest for
lengths differing by at most one, by transferring one unit from
a longer to a shorter chain. Thus the expected depth is at least

    (q−a) log₂(d!) + a log₂((d+1)!),   k = qd+a,  0 ≤ a < q.

This is k−q for q ≤ k ≤ 2q and Ω(k log₂(k/q)) thereafter.
The bound remains valid on averaging over coins. Conversely for
these cliques one may just sort the chosen balanced subsets.

## The exact zero-comparison test

For any pair graph the largest k attainable without queries is
its independence number. One direction uses the construction
above. For the other choose one endpoint per nonroot component.
No request between two such endpoints could be suppressed since
neither spoke has any known predecessor. More generally for arbitrary
nonempty subset requests of size at least two the representatives
must contain no entire request. If a request were contained, the
component it attaches to would have no available spoke to reach
another representative. Conversely contract all spokes outside
such a set and attach each request to a contracted endpoint.
