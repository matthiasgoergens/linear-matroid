# Short proofs after a sparse graph of known comparisons

**Update.** [Local sorting](LOCAL_SORT.md) handles direct conflicts
in arbitrary sparse graphs, with a separate bound for short paths.

**Theorem.** Let D be a directed acyclic graph of comparisons already
known on n labels, oriented cheaper to dearer. Suppose its underlying
undirected graph excludes a fixed clique as a minor. On **any matroid**
we can predict the minimum basis using O(n) further deterministic
comparisons, with at most

    number of labels lacking a true certificate of length ≤ d  +  εn

wrong bits, for any fixed positive integer d and fixed ε > 0.
If all labels have such certificates on the actual order, there is
an exact O(n) comparison algorithm under that promise. The algorithm
does not need the certificates, or their directions.

The minor restriction concerns D, **before transitive closure**.
The matroid need not be representable. In particular any planar
comparison transcript works, as does a comparison forest, no matter
how many chains are needed to describe its reachability relation.
Only comparisons cost anything. Searches for the sets below may be
exponential.

This extends [pooled search on chains](CHAIN_CLAIMS.md). The new
step finds a bounded set of labels to test against one target even
when the possible comparisons branch and rejoin arbitrarily.

## A reachability lemma

Write u ≤ v when u can reach v, allowing equality. Let B ≥ 1 be an
integer such that every simple undirected minor of the graph has at
most B times as many edges as vertices. For a distribution μ on
vertices put

    w(v) = μ{y : v ≤ y}.

Fix 0 < α ≤ 1. Call v heavy at w(v) ≥ α and eligible at w(v) ≥ δ,
where t = ceil(4B/α) and δ = α/(4t). Then there is a set of
O_B(δ⁻²) eligible vertices such that **every heavy vertex reaches a
member of the set**. The same holds after reversing the graph.

Here is a proof. Only the last step requires a bound on shattering.

### Two samples force a dense minor

For every distribution ν on heavy vertices, some eligible vertex
is reached with probability at least δ. Suppose otherwise. Draw t
sources independently from ν and t endpoints independently from μ.
The two samples are independent. Count ordered pairs of sample
indices, allowing repetitions of the vertices.

A given source reaches its endpoint with probability at least α.
Discard a reachable pair if its endpoint is eligible. This costs
at most δ in probability by conditioning on the endpoint. For each
remaining pair fix a path depending only on that source and endpoint.
Along the path w is nonincreasing. Take the crossing edge a → b
from eligible to ineligible. Discard the pair also if

* any other sampled source reaches a, or
* b reaches any other sampled endpoint.

Conditional on this pair of vertices, these tests cost at most
(t−1)δ each by a union bound. The first uses the assumption about
eligible a and the second uses w(b) < δ. Thus a pair survives with
probability at least α − (2t−1)δ > α/2. No independence of different
survival events is used.

The survivors form a simple bipartite minor after ignoring isolated
indices. On the source side take the eligible vertices reached by
that index alone. On the endpoint side take the ineligible vertices
reaching that endpoint index alone. Each nonempty source region is
connected to its source along any witnessing path, since earlier
vertices are eligible and reachable by no other source. The reverse
argument gives connectivity on the endpoint side. The two sides are
disjoint, and each surviving crossing edge joins its designated
regions. Repeated sample vertices cannot have surviving edges at
their repeated indices. The expected edge count exceeds αt²/2 ≥ 2Bt,
contradicting the density bound on at most 2t branch sets.

### From fractional to actual test labels

The empty-heavy case is immediate. Otherwise finite minimax, with
payoff one if the heavy vertex reaches the eligible vertex, gives
a distribution λ on eligible vertices under which every heavy
vertex reaches mass at least δ.

The sets of eligible vertices reached from a source have VC dimension
at most v = 2B+1. Indeed, if k vertices are shattered, number them
arbitrarily and assign every vertex reaching any of them to the first
one it reaches. Each marked vertex owns itself by the singleton
witnesses. The classes are connected along paths to their marks.
For i < j a vertex reaching exactly those two marks starts in class
i. On a path to j it can visit only classes i and j, giving an edge
between the two. Thus there is a clique minor and (k−1)/2 ≤ B.

For completeness, take two independent samples of size s from λ.
If the first misses a range of mass ≥ δ, choose one such range using
only the first sample. With probability at least 1/2 it has at least
δs/2 hits in the second sample, by the binomial variance bound for
s ≥ 8/δ. Instead randomly split the pooled 2s indexed draws. There
are at most ∑_{i=0}^v binom(2s,i) traces on the indices. This follows
by induction on the last index. The union of the two projected
families has dimension ≤ v and their intersection has dimension
≤ v−1, since a shattered set there gains the last index. Repetitions
do not increase dimension. Any trace of size ≥ δs/2 lies entirely
in the second sample with probability at most 2^(−δs/2). Twice the
product of these bounds is below one for s = ceil(C_v/δ²) with a
sufficiently large constant. Thus a hitting set exists. All the
sampling in this proof is existential. Exhaustive search suffices.

### Why excluding a clique suffices

For h ≥ 3 one may use B = 2^(h−3) for graphs without a K_h minor.
For h = 3 use the forest bound. Otherwise take a smallest counterexample
to the edge bound. Every edge has at least B common neighbours, or
contracting it loses at most B edges and gives a smaller counterexample.
In the neighbourhood of any nonisolated vertex the minimum degree
is therefore at least B. To handle equality use the strict induction
statement that every nonempty graph without a K_h minor has **fewer**
than B times its vertex count in edges, taking a smallest violation
of this strict statement throughout. The neighbourhood now contains
a K_(h−1) minor by induction, extended by the original vertex.

## Applying the lemma

Use [redirection](REDIRECT.md) to list all short feasible loss and
win claims at a target x. Remove forced literals. Only labels
incomparable with x remain. Paths between such labels stay among
them by transitivity. For every loss T and win U, some z in U
reaches some y in T. Otherwise putting the downsets of T and all
forced predecessors before x would realise both. If either family
is empty just give the other answer, choosing arbitrarily if both
are empty. Thus all claims in the remaining queries are nonempty.

Use the same record enumeration, histogram and weights as in
[chain search](CHAIN_CLAIMS.md#how-to-count-the-possibilities).
For a loss trial take the pool of currently weighted loss records.
Draw a record proportionally to its pool weight and then a uniform
endpoint y of its chosen T. This defines μ without any comparisons.

For each opposite U, every record has a reachable endpoint from
some z in U. Therefore μ assigns at least 1/d to the union of
their reachable sets. Some z in U has w(z) ≥ 1/d². Apply the lemma
with α = 1/d² on the induced comparison graph of incomparable labels.
Compare each test label to x.

* If all are cheaper, every U contains a cheaper z. No win claim
  can hold. Predict loss.
* A dearer test label reaches endpoints of records of total weight
  at least δ of the pool. Each such record requires a dearer label
  to be cheaper. Delete these records and retry.

Reverse all comparisons and signs for a win trial. This argument
also works for abstract opposing claims with the reachability
conflict property. The hitting set can change after every failure.

In the promised case each failure removes at least δ/2 of all
records. The bound for m targets is at most s times

    m + (2/δ) ln [2^m binom(n+dm,n)^2].

In particular for m = n the dependence on d is polynomial for fixed
B. Without the promise use the [weighted skips](CHAIN_CLAIMS.md#dropping-the-promise)
with accuracy ε/2 for m ≤ n. Each failure removes at least ρδ/2
of the total weight. This changes only the constant in the linear
bound. A true blank can cost one error and the skips add at most
εn errors on nonblanks. Choosing the promised algorithm requires
the promise. The second algorithm is valid on all inputs.

**Sufficient condition for the main goal.** On each minor, expose
such a D in expected O(n) comparisons with at most n/32 expected
blanks on each input. Taking ε = 1/96 leaves at most n/24 expected
mistakes, enough for [exact repair](../repair/SQUARE_REPAIR.md). D can use
any subset of learned inequalities, including transitive consequences,
but certificates must be valid relative to D alone. We do not know
how to obtain this preparation in general. A linear edge count by
itself does not bound the density of minors.

## More freedom in the graph

The test construction only uses **one conflicting pair** for each
opposing pair of claims. The original P can be arbitrary. For each
target we may choose k directed graphs on the other labels, with all
arcs justified by P, each satisfying the minor bound. Require that for
each T,U there be some graph in which some z in U reaches some y in T.
These graphs need not preserve other comparisons. In particular, when
checking this condition the claims can still be defined using all of P.

Apply the reachability lemma to each graph with α = 1/(kd²). For
every U the union over its endpoints and all k graphs still has
mass ≥ 1/d. One graph and one z therefore suffice. Test all k sets.
This proves the same linear bound for fixed k. The graphs can even be
chosen afresh in each trial, provided the condition holds between
the current pool and **every** opposite claim.

### Removing exceptional labels

For example suppose removing a set A of O(n/log(n+1)) labels makes
the original comparison graph exclude a fixed clique minor. Sort A
in linear comparisons. Keep the original claims and split witnesses
into paths missing A and paths through A. Use the graph without A
for the former. For the latter use A as a sorted chain. For each loss endpoint take the last member of A known no
dearer, and for each win endpoint the first member known no cheaper.
They give an ordered conflict whenever an original path goes through
A. Ignore x itself since no path between incomparable-to-x endpoints
can go through x.

More explicitly, for each opposite claim either at least half the
pool has a conflict avoiding A, or at least half has one via A. In
the first graph use α = 1/(2d²), keeping deleted vertices isolated
for the endpoint distribution. On the chain compare the last label
reaching an endpoint of at least 1/(2d) of the pool. In the second
case some win endpoint reaches such a label by pigeonhole. This
covers both cases with constant work. No search for insertion ranks
of the outside vertices is needed.

## Alternative for planar comparisons

Here is a direct way to obtain tests in the planar case. It also
applies to graph classes with comparable path separators. We use
the alternating layers and root-path separators from planar
reachability, as described in [Join-Reachability Problems in Directed
Graphs, p. 205](https://www.cs.uoi.gr/~stavros/C-Papers/C-2011-CSR.pdf#page=11).

In each connected component start with all vertices reachable from
a root. Add as the next layer all remaining vertices reaching the
accumulated set, then all remaining vertices reachable from it, and
alternate. At every step the accumulated set is connected. Each
boundary alternately forbids outgoing or incoming edges. Thus arcs
between layers run from odd layers to adjacent even layers. A
directed path crosses at most one boundary.

For each layer consider the window of that layer and its two neighbours.
Contract the earlier layers to a root if present, dropping later ones.
In this planar graph a spanning tree can be chosen so each root path
is a union of at most three directed pieces outside the contracted
root. Indeed within each layer follow shortest paths in its defining
direction to the previous layers, using the original root in layer zero.

Give each endpoint of a pool record that record's normalised weight,
for total mass at most d. Consider only windows of mass at least
1/(2d). There are at most 6d² since each endpoint occurs in at most
three windows. In each such window split components by root-path
separators until all remaining components have mass < 1/(2d).
A separator consists of three tree paths. To see the weighted form,
triangulate, put each vertex weight on an incident face and take a
centroid face in the dual tree of non-tree edges. The tree paths to
its corners contain the fundamental cycles of incident non-tree
edges. Those cycles separate the branches of the dual tree, each
of weight at most half. Tiny graphs can use singleton paths.
For each split keep the original window graph and tree and give
weight only to the component being split. The total number of
paths is bounded in terms of d since depth is O(log(2d)) and the
components split at each depth have disjoint mass. Ignore the
contracted root. Directed pieces are chains in the real order.

Let L be the number of these chains, counting overlaps. A vertex z
that reaches an endpoint in at least 1/d of the pool has all its
paths in the window centred at its own layer. Less than 1/(2d)
of the pool can escape the separators along paths avoiding them.
Consequently on some chain the first vertex reachable from z
itself reaches an endpoint in at least 1/(2dL) of the pool.
Test the last vertex meeting that threshold on each chain, if any.
This covers every such z. If L = 0 there is no such z. Each opposite
claim has such a z by counting records. A failure removes at least
1/(2dL) of the pool, so the same accounting applies.

## Verification boundary

[ReachMinor.lean](../../LinearMatroid/ReachMinor.lean) proves the crossing
edge lemma, the disjoint connected branch model for a retained subset
of sampled pairs, the clique model from singleton and pair traces,
and the survival and density arithmetic in integer units.
[PathClaims.lean](../../LinearMatroid/PathClaims.lean) checks the layer
rule, selection of the last qualifying path vertex and the charge
after accounting for escapes. [ChainClaims.lean](../../LinearMatroid/ChainClaims.lean)
checks the earlier histogram and elimination lemmas.
The probability argument, minimax, net construction, graph separator
existence and assembly into a comparison algorithm remain written
proofs.
