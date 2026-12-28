# A common sample for arbitrary matroids

**Update.** [Growing conflicts](GROWING_CONFLICTS.md) give one
deterministic sample on arbitrary matroids for every fixed α < 1
and log₂ L ≤ n^α. The [older random sample](../sampling/SHARED_SAMPLE.md)
already allows larger lists when the input is fixed before sampling.
The distinct contribution here is simultaneous separation for all
orders by one common sample.


The [four-label packing](SHORT_CONFLICTS.md) uses a field. Allow
six labels per conflict and we obtain a weaker bound on **every
matroid**. All logs are base two except ln.

**Theorem.** For every n-label matroid, any list of L possible
minimum bases with

    log L ≤ 2^√(log n)

can be resolved in expected O(n) comparisons whenever it contains
the true minimum. The list need not come from a comparison history.
The solver is Las Vegas on all orders. If the list misses, its cost
bound depends on the error of the resulting prediction. Unweighted
computation is free.

In particular we can handle L = exp((log n)^c) for every fixed c.
Nothing in the proof gives such a list for the unrestricted problem.

## Remove a maximal family of short cycles

For two bases contract their intersection and restrict to their
symmetric difference as in [short conflicts](SHORT_CONFLICTS.md).
Write X,Y for the two resulting disjoint bases of size d.
Direct all feasible one-element exchanges out of each basis,
so the arrows alternate between X and Y.

Pack vertex-disjoint directed cycles of length at most six until
none can be added. If k cycles were packed, t ≤ 3k vertices have
been removed on each side. Write K for the removed Y vertices.
On the remaining d−t vertices of X draw i → j when there is a path
i → y → j through some y in Y ∖ K. This new digraph has no loops,
digons or directed triangles. Any such cycle would lift to a
directed closed walk of length at most six on remaining labels,
and thus contain an available directed cycle.

**Rank bound.** Every induced acyclic subset S of this digraph has
size at most t. Start with (X ∖ S) ∪ K. It spans all of X. Indeed,
process S in topological order. To span j it suffices to span all
its incoming Y neighbours by the fundamental circuit of j at Y.
Those in K are available. For each remaining such y it suffices
to span all its incoming X neighbours, by its circuit at X. Those
in S precede j by construction and have already been spanned.
Thus d ≤ d−|S|+t. This proves the bound and in particular t ≥ 1
when d ≥ 1.

## How large can the residual digraph be?

Here is an elementary bound for digraphs without loops, digons or
directed triangles. Write a for maximum induced acyclic size.
Define N(0) = 0 and

    N(t) = t (N(floor(t/2))+1).

If a ≤ t the number of vertices is at most N(t).

Induct on t, the zero case being immediate. Put b = N(floor(t/2)).
Every nonempty induced subgraph has a vertex with indegree or
outdegree at most b. Otherwise choose any vertex v. By induction
both the incoming and outgoing neighbourhoods have acyclic
subsets of size greater than floor(t/2). These are disjoint.
No edge goes from the outgoing to the incoming neighbourhood,
since that would close a directed triangle. Hence their union is
acyclic and has size greater than t, a contradiction.

Repeatedly remove such a vertex, then colour in reverse removal
order with b+1 colours. Avoid the colours of its at most b already
coloured neighbours on the chosen side. Each colour induces an
acyclic graph since no new monochromatic cycle can be created.
Thus there are at most (b+1)t vertices.

For j = floor(log t), expanding the recurrence gives

    d ≤ t + N(t) ≤ (j+2) t^(j+1) / 2^(j(j+1)/2).

Indeed each term is at most the full product of the positive
arguments t, floor(t/2), …, 1. Therefore

    log d ≤ ½(log t)² + O(log t + 1),
    k ≥ 2^(√(2 log d) − O(1)).

## From disjoint cycles to a comparison algorithm

Take P = b'(1+log b'), b' = 1+log(1+log n), and D = ceil(n/P).
For each pair in the list with d ≥ D fix one maximal packing.
Sample labels independently with probability p = 1/log(2n).
The probability that a given packing contributes no complete
cycle is at most

    exp(−k p⁶) ≤ exp(−2^(√(2 log D) − O(1)) / log⁶(2n)).

The exponent in magnitude dominates 2 ln L + ln 4 for all sufficiently
large n under the theorem's hypothesis. Indeed √(2 log D) − √(log n)
grows faster than log log n. Union bound over the pairs and Markov
on size give a common sample of size at most 2pn hitting every
packing. Find it by exhaustive unweighted search. For bounded n
sort everything.

Sorting the sample costs O(n). Reject every listed basis with a
contradicted exchange inside the sample. Each hit rules out at
least one endpoint since the arrows cannot all increase on a cycle.
A listed true basis survives. Predict any survivor (any basis if
none survive) and use [one-shot repair](../repair/REPAIR_FRONTIER.md).
On covered inputs fewer than 2D membership errors remain. This
proves the theorem.

## A necessary condition on hard priors

As in [the representable case](SHORT_CONFLICTS.md), the
[posterior reduction](POSTERIOR.md) now forces the mass of the
most likely L answers to vanish along any sequence of priors with
linear membership variance and learning rate tending to zero.
Even an adaptive expected-linear-cost generator of lists of this
size must have vanishing coverage on such a sequence. The same
truncation proof applies without any restriction on the matroid.

The remaining gap is large. The menu of all bases can have log L
linear in n. Only the number of listed candidates enters the
argument, so an unweighted description of a smaller family by its
affine dimension or tree structure can still be useful separately.

## Lean proof

[ConflictPacking](../../LinearMatroid/ConflictPacking.lean) proves
`residual` under the list rank axioms of the executable. It takes
two disjoint bases, removed Y labels K and surviving X labels L.
It assumes there are no remaining closed walks of four or six
arrows (including repeats, hence excluding two-cycles). It proves

    |L| ≤ limit(|K|),    limit(0) = 0,
    limit(t) = limit(t−1) + limit(floor(t/2)) + 1.

This uses an alternative to colouring. At v the smaller of the two
neighbourhoods has size at most limit(floor(t/2)) by the same
triangle argument. Remove it and v. An acyclic set on the rest
could adjoin v at one end, so the residual cap falls by one.
Summing the recurrence shows limit(t) ≤ t(limit(floor(t/2))+1)
by monotonicity. Thus it gives at least the bound used above.

The rank part uses `partner` twice. If an element of S remains
unspanned there must be an unspanned predecessor in S, impossible
in a topological order. The translation from maximal packings,
the asymptotic estimate and the sample argument are written proofs.
