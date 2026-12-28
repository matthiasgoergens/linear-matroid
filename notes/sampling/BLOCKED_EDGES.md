# Reopen a constant fraction of a solved mixed sample

[Fresh tickets](../repair/FRESH_TICKETS.md) use separate starts on the two
shores to turn this flexibility into a recursive repair bound.

**Theorem.** Fix an arbitrary matroid, strict weight order and prediction
B. Solve one independent rate-p [mixed pilot](MIXED_FIBRES.md), with
0 < p < 1 fixed. Retain all surprises J. Allow each other sampled label
to be withdrawn independently with any fixed probability q < 1.
Let P be the labels we must keep. With **expected O(n) additional
comparisons**, we can now answer *all* the following queries without
further comparisons.

> Given any sample containing P, will it have exactly the same surprises?

The bound holds even conditional on any feasible J. It averages over
the remaining pilot randomness, withdrawals and algorithm coins.
In particular it applies at p = 1/3, q = 2/3 in
[thinned repair](../repair/THINNED_SQUARE.md). It allows a new sample
to add originally blocked labels and to omit any subset of the permitted
withdrawals. We can choose a largest compatible sample, or maximise any
public score over them, after seeing the comparison results. On a yes
answer the new optimum is immediate. On a no answer the oracle does
not return the new optimum.

The surprising point is that the graph we recover can have a
**superlinear expected number of edges**. The proof bounds the sum
of logarithms of degrees. We make no linear total time claim.

## What to recover

Use the [fibre theorem](MIXED_FIBRES.md#the-fibre-theorem). Given J
the optional vertices form a bipartite graph H. The random optional
sample Z is a graph independent set with probability proportional to
λ^|Z|, where λ = p/(1−p). For a vertex v let

* b(v) count its neighbours in Z,
* a(v) count its neighbours u with b(u) = 0, including selected u.

Let R be the retained part of Z, so P = J ∪ R. Let U consist of the
optional vertices having no neighbour in R. We can find the forced
absences, optional vertices and U with a constant number of
[neighbourhood queries](MIXED_FIBRES.md#the-two-filters-are-neighbourhood-queries).
Recover all edges of H[U]. Then a proposed sample containing P works
exactly when its part outside J is contained in U and independent there.

## Charge each edge to one endpoint

Write N for the number of vertices of H. For any s,t in [0,1] with

    r = (1 + λs)(1 + λt)/(1 + λ) < 1,

we have the following bound, summing over both orientations of every
edge and taking 0⁰ = 1.

    E Σ_(u,v) s^b(u) t^b(v) ≤ 2N/(1−r).                       (1)

To prove it first orient each edge from smaller a to larger a, breaking
ties by label. Mark u → v. Remove all h = b(u) selected neighbours of
u, obtaining Y. Now u is one of the a_Y(v) available neighbours of v.
The value b(v) is unchanged since no neighbour of u is a neighbour
of v. Also

    a_Y(u) = a_Z(u) ≤ a_Z(v) ≤ a_Y(v).

Indeed all vertices removed lie across from u, so the availability
of its neighbours depends only on the unchanged shore. Every removed
vertex is an available neighbour of u in Y, by independence of Z.

Given Y and v, put d = a_Y(v). There are at most d choices for u,
then at most binom(d,h) choices for the removed subset. The record
determines Z by union. Its probability weight relative to Y is λ^h.
Thus the sum for this orientation is at most

    E Σ_v a(v) (1 + λs)^a(v) t^b(v).

For each v separately condition on the selected set on **its own**
shore. Now a(v) is fixed and b(v) is binomial with a(v) trials and
probability p. Indeed the available vertices across from v are selected
independently. The conditional contribution is exactly a(v) r^a(v),
at most 1/(1−r). Exchange s and t for the reverse terms. This proves
(1). The orientation is only for counting. No algorithm needs a(v).

**All bounded withdrawals at once.** For any fixed k let L consist
of the vertices with b(v) ≤ k. Taking s = t small and positive in
(1) gives E|edges of H[L]| = Oₚ,ₖ(N). In k+1 batches per shore find
up to k+1 selected neighbours per vertex by repeated set extrema,
excluding previous hits. This identifies L and its blocker lists.
Learn H[L] by [reporting both ends](MIXED_FIBRES.md#list-all-conflicts-between-individually-safe-additions).
This answers every query withdrawing at most k optional sampled
labels, chosen even **after** the comparisons, plus arbitrary additions.
Any added vertex must be in L, and every blocker must be withdrawn.

## Random withdrawals of unbounded size

Let d(v) be the degree in H[U], zero off U. Conditional on Z, endpoints
of an edge have disjoint blocker sets. Thus both survive with probability
q^(b(u)+b(v)). Choose a constant 0 < c < 1 small enough that (1)
holds with s = cq, t = q. This is possible precisely because q < 1
makes the inequality strict at c = 0. Hence

    E Σ_v c^b(v) d(v) ≤ 2N/(1−r).

This asymmetric choice is important. For the unweighted edge count
we would need s = t = q, which can fail. Now use

    ln(1+d(v)) ≤ c^b(v) d(v) + 1[v ∈ U] b(v) ln(1/c).

On U multiply 1+d by c^b and use ln(1+x) ≤ x. Off U both sides
vanish. Given Z the last term averages to b(v) q^b(v) ln(1/c),
at most ln(1/c)/(1−q). Thus the expected sum of log degrees is linear.

Here is a direct implementation via the [pointwise graph theorem](../entropy/STAR_ENTROPY.md).
On U, unweighted incidence is known. Each requested comparison decides
whether a potential edge is present. The degree vector determines
every answer. Indeed if two orientations agree in outdegrees (equivalent
to the active degrees by the bipartition), their differing edges form
a balanced directed graph, hence contain a directed cycle unless empty.
A strict order forbids such cycles. Assign each feasible vector mass
proportional to the product over vertices of 1/((d+1)(d+2)). The
normalising sum is at most one by telescoping. Its description cost
is O(N + Σ ln(1+d(v))). The pointwise algorithm learns the graph
within that expected comparison bound. Its fresh coins work for each
fixed realised query graph and order.

There is also an elementary way to get the same bill using only
[bucket correction](../batches/BUCKET_GRAPH.md#peel-both-ends).
Run the peeling algorithm with b = 2^j buckets **squared** at round
j. Its round bill has a factor j+1. Instead take b = 2^(2^j).
A vertex of initial degree d survives to round j+1 with probability
at most min(1,d/b), by the same isolation and verification test.
Thus its expected charge is at most a constant times

    1 + Σ_{j≥0} 2^(j+1) min(1,d/2^(2^j)) = O(1 + log(1+d)).

Sum the geometric costs through the first b ≥ max(2,d), then use
the squaring of b for the tail. Empty vertices are discarded by
verification and every reported orientation is exact. This route
avoids any prior or minimax construction.

## Why counting edges alone fails

For s = t = q the condition in (1) is q < 1/(1+√(1+λ)).
Above this threshold there are graphs with superlinear expected
edge count after thinning, conditional on J.

Take a complete bipartite core with m vertices per shore and attach
l private leaves to every core vertex, with m = floor((1+λ)^l).
Summing over the leaves gives the core activity λ/(1+λ)^l.
The probability the core is empty is therefore

    1 / (2(1+λ/(1+λ)^l)^m − 1) ≥ 1/(2 exp(λ)).

Given this event the leaves are independent rate-p coins. Each core
vertex belongs to U with probability (1−p+pq)^l independently.
The expected number of surviving core edges divided by the total
vertex count 2m(l+1) is therefore bounded below by a positive
constant times

    ((1+λq)²/(1+λ))^l / (l+1),

which diverges. This includes p = 1/3, q = 2/3. The equality case
for the edge count is left open here.

These graphs really occur. Use a binary representation with the
identity on one shore as the prediction B, the incidence columns
of the other shore, and every outsider cheaper than every row.
Condition on J empty. The fibre graph is exactly the prescribed graph.
The conditioning event may be rare. This example rules out a uniform
conditional linear edge bound, and implies no comparison lower bound.

## Checks and scope

[Lean](../../LinearMatroid/BlockedEdges.lean) checks the encoding
invariants, recovery by union, and the geometric charge inequality.
The weighted counting, sampling, graph recovery and example above
are written proofs. [Exact enumeration](../../scripts/check_blocked_edges.py)
checks the stronger coefficientwise counting inequality on 4,612
graphs and 181,831 independent sets.

The new freedom is to choose which compatible pilot to reuse. Using
an optimised sample in place of independent tickets in the recursive
repair bound would require a new analysis of the final filters.
