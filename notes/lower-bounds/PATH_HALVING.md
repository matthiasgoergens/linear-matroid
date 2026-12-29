# Short certificates after any linear comparison transcript

**Update.** [Restarting the search](CLAIM_BATCHES.md) removes the
additive error term for two-sided short proofs.

[One-sided short proofs after any transcript](MARK_LEVELS.md) suffice
for noisy recovery with no overlap restriction. For the general conjecture
it would suffice to expose constant-length proofs for a positive fraction
of winners in expectation using expected linear comparisons.

**Update.** [Fractional countertests](FRACTIONAL_CLAIMS.md) allow
long opposite proofs and require short wins on only a positive fraction.

**Theorem.** Fix d ≥ 1 and ε > 0. On a known n-label matroid let P
be any transcript of m weight comparisons. Count a label as easy
if on the actual order there exist at most d further true comparisons
which, together with P, determine whether it belongs to the minimum
basis. They may compare any labels. The algorithm is given neither
the comparisons nor the easy labels. Let h be the number of other
labels. In

    O_{d,ε}(n log₂(2+m/n))

expected further comparisons on every input, we can output a set
with at most h + εn membership mistakes. Under the promise h = 0
a separate algorithm returns the exact basis within the same bound.
Use a strict order throughout, breaking ties consistently. Assume
n ≥ 1. Unweighted computation, including exhaustive search, is free.

**There is no restriction on the length of paths, the degree or the
minors of the comparison graph.** In particular *any* expected linear
preparation on each minor that leaves at most n/32 labels without
short actual certificates in expectation suffices for the general
linear comparison conjecture. Use ε = 1/96 and [exact
repair](../repair/SQUARE_REPAIR.md). The random preparation length causes
no problem since n log₂(2+m/n) = O(n+m). We have not established
that such a preparation always exists.

The key step is a reduction from long paths to short ones. We retain
half the labels. Two short parallel computations on all the old edges
produce a graph on the retained labels that preserves long paths.
Even a path avoiding *all* retained labels transfers. New comparisons
made during compression are essential to the argument.

## What the search needs

Orient known edges from cheaper to dearer. Include equality in
reachability. Apply [redirection](REDIRECT.md) to the **original**
transcript to enumerate feasible loss and win claims of length at
most d for each target x. Remove forced literals. A loss claim T asks
that all its endpoints precede x, a win claim U that all follow x.
For every opposite pair there is a directed path from some z in U
to some y in T. Otherwise the downsets of T together with the forced
predecessors of x could be put before x, satisfying both. The same
algorithm applies to any system of at most n queries with these
conflicts.

Here are the precise hypotheses of the [two-test sweep](BAND_SWEEP.md#one-sweep-over-the-heavy-rows).
For each original reachable pair z,y assign a level c(z,y). Provide
two partial maps Aᵢ,Bᵢ to active labels at each level.

* **High pairs.** If c(z,y) ≥ i, the comparisons certify
  z ≤ Aᵢ(z) ≤ Bᵢ(y) ≤ y. Whenever the maps are defined they satisfy
  the respective outer inequalities.
* **Low pairs.** Make an undirected graph on original labels from
  all pairs with c(z,y) ≤ i. For labels at distance at most four in
  this graph know the comparisons of their A images and of their B
  images when defined. In a forward trial a missing B is formal bottom.

These conditions include the level of equality in both directions.
Reversal swaps the maps. Unlike the earlier construction, we need
no single original vertex hitting every high path of a given type.

For clarity, take a weighted loss pool from [pooled
search](CHAIN_CLAIMS.md). Let μ choose a record by weight then a
uniform endpoint of its nonempty claim. Each opposite U contains a
z whose reachable row has μ-mass ≥ α = 1/d². Among remaining such
heavy rows choose the smallest weighted median level i. The selected
row has at least α/2 mass in low pairs, and every remaining row
has at least α/2 in high pairs. On that low part take a weighted
median q of Bᵢ values. Keep the chunk at or below q. It has mass
at least α/4. A high contact with the chunk is covered by q if real.
A low contact is covered by the maximum Aᵢ value of all low contacts.
Those sources are within four low edges of one another. For every real nominee the known comparisons give

    μ{y : nominee ≤ y is known} ≥ α/4.

Indeed q is below the upper half and the other nominee is an A
value of a remaining row. Remove all rows touching the chunk.
Successive chunks are disjoint, so at most 8/α nominees suffice.
Compare them to x. A dearer nominee eliminates at least α/4 of
the pool, otherwise every opposite claim is blocked. The reverse
trial uses the same preparation. This gives the exact promise
bound via the exponential record count and the mistake bound via
[weighted skips](CHAIN_CLAIMS.md#dropping-the-promise) with ε/2.
The additional search cost is O_{d,ε}(n).

## One round

Start with D₀ the transcript graph on H₀ = E and both maps the
identity. At round i let D = Dᵢ have N vertices H and M edges.
Every edge represents a proved strict comparison. Multiple equal
edges may be merged. A pair is live if it has survived every earlier
round. Its images u = Aᵢ(z), v = Bᵢ(y) exist and satisfy u →* v
in D. Stop when N < K = 32, assigning the current level to all
remaining live pairs.

### Choose exactly floor(N/2) retained vertices S

For each vertex find its K cheapest reachable vertices and its
K dearest predecessors, including itself. Use K successive
[set minima and maxima](../../THEORY.md#verification-and-sampling)
batches on at most N sets of N keys in each direction, dropping
each returned extremum from its own set. Short lists are allowed.

Choose a floor(N/4)-element sample missing few full lists. Its
expected number of misses under uniform sampling is at most

    2N (1−7/32)^32 < N/32.

A choice meeting that bound can be found by enumeration. Retain
the sample and the owner of every missed full list. Also retain

* all vertices of undirected degree greater than 32M/N,
* all vertices whose combined number of preimages under Aᵢ,Bᵢ
  exceeds 32n/N, ignoring undefined values.

The two extra groups have size at most N/16 each by summing degrees
and preimages. Thus we can fill arbitrarily to floor(N/2).

On H compute a(u), the cheapest reachable member of S, and b(v),
the dearest member of S reaching v, whenever they exist. Use batched
extrema again. Each retained vertex maps to itself both ways. Set

    Aᵢ₊₁ = a ∘ Aᵢ,      Bᵢ₊₁ = b ∘ Bᵢ.

Missing entries stay undefined. Along any path of K edges from u
to w, a(u) exists and a(u) ≤ w. Indeed the path gives at least K
distinct descendants at most w, and some member of the first K
was retained, if only u itself. Dually w ≤ b(v) along any K-edge
path from w to v.

### Construct Dᵢ₊₁ on S

Whenever we add a weak inequality below, omit loops. Keep all
other indicated arcs, even if stronger information is available.

1. For every edge p → q put a(p) → a(q) and b(p) → b(q) when
   defined. Reachability inclusion proves these inequalities.
   If u →* v visits a retained vertex s, the a images up to s
   and the b images from s give a path from a(u) to b(v).
2. Put M₀(w) = a(w), L₀(w) = b(w). For j = 1,…,K compute

       Mⱼ(w) = max {Mⱼ₋₁(p) : p → w},
       Lⱼ(w) = min {Lⱼ₋₁(q) : w → q}.

   Ignore missing terms and leave empty extrema missing. Add every
   input-to-maximum and minimum-to-input arc. One batched call per
   direction per layer suffices. The indices of the cells run over H,
   but all their values and the new arc endpoints belong to S.
3. Add M_K(w) → L_K(w) when both exist. Every input contributing
   to the maximum comes from a vertex exactly K steps before w
   along some path. Hence M_K(w) ≤ w by the list guarantee.
   Symmetrically w ≤ L_K(w). This proves the connecting edge without
   any comparison to w.

**Long paths transfer.** On a path of length at least 2K take w
exactly K steps before v and p exactly K steps before w. The a
images take a(u) to a(p). The maximum layers take a(p) to M_K(w).
The connecting edge and minimum layers take us to b(v). In particular
the retained keys used on this new path may be off the original path.

The new graph has at most (2K+2)M + N edges. We have avoided adding
one edge per long reachable pair. All comparisons so far in this
round cost O(N) in expectation. The constant depends on K.

### Assign levels

For each live pair check reachability from a(u) to b(v) in the
new graph, requiring both to exist. Keep successes live. Give the
others level i. Thus the high condition holds by induction. Every
path between the current images of a dropped pair has fewer than
2K edges and avoids S, by the two transfer arguments. No assumption
that induced reachability survives arbitrary vertex deletion is needed.

## Paying for low pairs

Write Nᵢ = floor(n/2^i) and Mᵢ for the edge count. The recurrence
gives Mᵢ ≤ (2K+3)^i (m+n), so

    log₂(2+Mᵢ/Nᵢ) = O(i+1+log₂(2+m/n)).

At level i, the nonretained subgraph has maximum degree at most
32Mᵢ/Nᵢ. All images of dropped partners of a fixed original z lie
in its ball of radius 2K there. Each partner image has at most
32n/Nᵢ preimages. The same reasoning holds at a fixed original y
with the two maps exchanged. Consequently the undirected graph of
pairs dropped *in this round* has maximum degree at most

    2 (32n/Nᵢ) (1+32Mᵢ/Nᵢ)^(2K).

At the terminal level use the trivial bound n ≤ 2^i K.
Even for the union of all levels through i the log of one plus
maximum degree is therefore O(i+1+log₂(2+m/n)). Denote this
union's maximum degree by Δᵢ.

The comparisons required by the low condition have a graph on
Nᵢ keys with at most 2n(1+Δᵢ)^4 edges. We can request them
**after** all levels are assigned. As in [the degree-band
calculation](BAND_SWEEP.md#cost-of-all-thresholds), indegrees encode
an acyclic orientation. On N vertices with e edges there are at most
(1+2e/N)^N acyclic orientations. Apply [graph learning](../entropy/STAR_ENTROPY.md)
with the uniform menu and its pointwise guarantee, conditional on
this chosen graph. The expected comparison cost is at most

    O(Nᵢ [i+1+log₂(2+m/n)]).

Summing this geometric series proves the theorem. Free work includes
enumerating paths, testing reachability and constructing the requests.

## Checks and limits

[PathHalving.lean](../../LinearMatroid/PathHalving.lean) proves that the
propagation values come from the stated layers, proves validity of
the connecting inequalities from the K-step guarantees and constructs
the projected walks for both kinds of paths. [BandSweep.lean](../../LinearMatroid/BandSweep.lean)
and [ChainClaims.lean](../../LinearMatroid/ChainClaims.lean) cover earlier
search lemmas. The sampling, size analysis and end-to-end composition
are mathematical proofs.

[The reference check](../../scripts/check_path_halving.py) checks the projected graph,
all disappearing pairs, and the two-test search under the resulting
partial information. It also forces a path of length 64 with no
retained vertex on any path between its endpoints. That fixture tests
the connecting edge with a prescribed half of the labels. Random
recursive tests use the stated sample selection rule. The program simulates
the extrema and graph reports by direct enumeration and does not
implement the fast comparison subroutines.

The theorem does not identify which labels have short proofs. That
stronger [hypergraph search problem](PAIR_CERT.md) remains separate.

[One witness per disjoint successor set](CONE_PACKING.md) uses the same preparation to compress certificates.
