# Recover short paths instead of listing improving exchanges

[Screening intervals](INTERVAL_SCREEN.md) handles hidden wide brackets
and gives o(n L) expected comparisons when normalised switch counts
vanish at the single scale 2^L, with L the general comparison factor.

Fix a reference basis B of an n-label matroid with strict priorities.
Join b in B to x outside B when B−b+x is a basis and x is cheaper.
Let t ≥ 1 bound the **bandwidth** of this improving graph, the maximum
edge length in some numbering by distinct consecutive integers.
Neither the numbering nor the graph nor even t needs to be given.

**Theorem.** The exact minimum basis costs expected O(n L(t))
additional comparisons on this input, where H(t) = 1+log* t and
L(t) = ceil(H(t) log₂²(2H(t))). Obtaining B is extra. We use no
hypothesis on the improving graphs of minors. All structural work,
including searching all numberings, is free.

The [treewidth algorithm](../exchanges/EXCHANGE_BOUNDARY.md) first learns the
graph, giving O(n log(2+t)) here. We get the improvement by finding
an approximate layout in expected linear comparisons. We can afford
a large distortion because [FLOOD](../general/FLOOD.md) will solve small minors.

**Application to unsorted anchors.** Suppose each label has a single
specified anchor within t positions of it in the true order, using
m distinct anchors. Compute a basis for the proxy order by anchor
weight with public ties. Every improving edge at this basis has
true length at most 2t. Indeed its basis endpoint comes first in
proxy order and last in true order. Hence the additional cost after
forming the proxy is O(n L(t)). The proxy itself costs expected
O(n + m L(n)) by splitting packets into groups of size L(n) and
using the [repeated-key solver](../adaptive-tests/BLOCK_PILOT.md#4-exact-solution-with-polynomially-many-copies-in-h).

For example, with m ≤ n/L(n) and t = 2^O(L(n)), we get the rate
L(L(n)) in place of L(n). The [packet threshold result](../packets/PACKET_THRESHOLD.md)
gives **two** candidates with exceptions. This application requires
one known good choice for every label. It does not resolve that case.

## A linear-comparison spanner

Take any public bipartite graph with one proposed comparison per
edge, always guessing the left key cheaper than the right. An edge
is active when this guess fails. Suppose the active graph has
bandwidth at most t. Given t we find a subgraph of active edges in
which every active edge has a path of length at most

    R = 2^O(log₂²(2t)).

This takes expected O(n) comparisons, with an absolute constant.
Even if the bandwidth guess fails the stretch guarantee still holds.
The running cost may increase. Graph distances below are undirected.

Use fair half samples, alternating the two sides as in
[cell spanning](CELL_SPAN.md). Stop after 2 ceil(log₂(2t)) levels.
There learn all active edges by [correcting guesses](BUCKET_GRAPH.md).
The expected number of surviving edges is at most nt times 2 to the
negative depth, since there are at most nt original edges and both
endpoints must survive. Thus even the bound linear in vertices plus
errors suffices at the bottom. Its stretch is one.

At an internal call sample the rows S and recurse on these rows
and all columns (swapping sides and reversing the tests as necessary).
Let F be the returned spanner of stretch r. Keep its edges. Set

    a = 8t r,   b = ceil(log₂(2ta)),   h = 8b.

Partition the column vertices using the metric of F as described
below. Each part has diameter at most 2ah in F. For every omitted
row and every part containing an active neighbour of that row, obtain
one such edge. This is one [sparse extrema batch](SPARSE_MAXIMA.md),
guessing the row beats every column in each part among its public
neighbours. If K row-part pairs are positive and N vertices are
present, the expected cost is O(N+K). Add the reported edges. Now
every omitted-row edge has a path of length at most 1+2ah, via
the reported neighbour and F. Use this as the next stretch bound.

### A partition in the learned graph

In F give each vertex v an independent nonnegative integer Zᵥ with
Pr[Zᵥ ≥ i] = 2^(−i). Cap it at h. Assign each column y to the centre
maximising

    min(h,Zᵥ) − ceil(dist_F(v,y)/a),

with public tie breaks, ignoring other components. Its own score
is nonnegative so its centre lies within ah, proving the diameter.

For any fixed column y the radius-a ball about y meets **O(1) parts
in expectation**. A centre winning anywhere in this ball scores
within two of the maximum at y since each score changes by at most
one. Only centres within (h+1)a need be considered. For Zᵥ ≤ h−3,
increase that centre's draw by three. It now wins uniquely at y.
This costs a factor eight in probability and the images are disjoint
over possible centres by uniqueness. So the expected count of these
centres is at most eight. The other centres contribute at most

    (1 + 2t(h+1)a) 2^(−h+2) = O(1),

because F is a subgraph of a bandwidth-t graph. The proof uses
uncapped random variables only for analysis. Finite random draws
suffice. No bandwidth layout is needed in the algorithm.

### Why the total number of positive pairs is small

In the **actual** graph induced by S and the columns, let p(i,S)
be the largest number of active neighbours of omitted row i at
pairwise distance greater than 8t, allowing infinite distances.
A maximum packing covers all its neighbours by radius-8t balls.
In F these are covered by radius-a balls around the same centres.
Condition on the sample and child result before partitioning.
Consequently row i contributes O(p(i,S)) positive pairs in expectation.

Flip each row's sampling coin separately to get

    E Σ_{i outside S} p(i,S) = E Σ_{i in S} p(i,S−i) ≤ 2N.

To see the inequality, for each sampled row keep just the edges to
one maximum packing computed with that row absent. The union has
no cycle of length at most 8t. On such a cycle the two neighbours
of any row would be joined by the rest of the cycle avoiding it,
contrary to their separation. The union still has bandwidth at most t.

A graph on N vertices with more than 2N edges has a nonempty
subgraph of minimum degree at least three, by repeatedly deleting
vertices of degree at most two. In the absence of cycles of length
at most 8t, the nonbacktracking walks of length 4t from one vertex
have distinct endpoints. Repetition within a walk or a collision
between paths would give a cycle of length at most 8t. There are
at least 3·2^(4t−1) endpoints, but bandwidth allows only 1+8t²
positions within reach. This is impossible for t ≥ 1 (the first
quantity grows by 16 per increment, the second by at most four).

Thus each internal call costs expected O(N). Every two levels the
expected size halves. The total expected number of reported edges
and comparisons is O(n). To check the stretch, put l = log₂(2t).
Writing u = log₂ r, a step increases u by O(l + log₂(2+u)).
For instance log₂(2+u) ≤ O(l) + O(u/l) by scaling by l.
Iterating u' ≤ (1+O(1/l))u + O(l) for O(l) steps gives O(l²).

## Exact optimisation

Compute a minimum bandwidth layout of the reported subgraph. If its
bandwidth exceeds t, the guess was too small. Otherwise **all actual
improving edges have length at most w = tR** in this layout by
the path guarantee. This implication holds even on a wrong guess.

Recursively bisect consecutive intervals in this layout, stopping
at size at most 2w. For each interval U there are at most 2w
external neighbours, all within w positions of its ends. There are
O(n/w) nonroot intervals. Obtain their actual external neighbours
in one batch by [cell coverage](CELL_SPAN.md), charging each active
edge to every (interval, external neighbour) pair it witnesses.
The number of covered pairs is O(n), so this costs expected O(n).

Apply [exchange boundary propagation](../exchanges/EXCHANGE_BOUNDARY.md#compose-without-paying-for-entire-subtrees)
bottom up. In each interval solve with the external improving
challengers released and then with the external improving rows
released. The agreeing internal decisions are valid in every larger
release. At most 2w labels differ. Fix the agreeing decisions before
the parent's two solves. The leaves have size at most 2w and each
parent has at most two children. All residual solves have size O(w)
and total volume O(n), including external neighbours. At the root
the two answers agree. Use FLOOD at cost O(n L(w)) = O(n L(t)).
Any order in which the algorithm finds B, or a random choice of B,
can be conditioned on before drawing the fresh coins.

Finally, for unknown t, try budgets 2^j n times a sufficiently large
constant starting at j = 0. Use the largest integer guess at most n
with L(guess) ≤ 2^j. Abort on timeout or excessive reported bandwidth.
Every completed answer is correct. Once the rate budget reaches the
true rate, each fresh trial succeeds with probability at least 3/4
by Markov, so geometric summation proves the adaptive bound.

## Two pointers to one, allowing hidden exceptions

Suppose each label x has anchors a ≤ x ≤ b, and except for q labels
at least one endpoint is within t true positions. Use m anchor IDs.
For any positive integer k, O(n log₂(2k)) comparisons give a tighter
interval using at most (1+2k)m anchor IDs total. **Both** new
endpoints are within t except on at most

    q + 2n/k + 2m

labels. Thus one can use the new lower endpoint as the proxy.
The extra exceptions need not be identifiable.

For each a partition its lower-endpoint list of size s into at most
k consecutive chunks of size at most ceil(s/k) by multiselection.
Repeated median selection suffices by splitting at the middle desired
boundary, with linear work per depth. Use the maximum of each chunk
as a new upper bound on its labels. Among labels with x−a ≤ t
in true ranks, only the last chunk meeting that prefix can get an
upper bound farther than t. Do the reverse on each b list, using
chunk minima as new lower bounds. Intersect with the old interval
by direct comparisons. Summing the two rounding losses proves the
bound. A missing upper or lower endpoint can use a common sentinel
outside all ranks, with the same proof.

For fixed ε, use k = O(1/ε) sufficiently large and sample at
1/d with d a sufficiently large multiple of k L(n) in the
[packet algorithm](../packets/PACKET_THRESHOLD.md). With its inverse-logarithmic
hypothesis and a suitable t = 2^Oε(L(n)), we get O(n/L(n)) expected
proxy keys and at most εn expected exceptions. Use the sample labels
as their own proxies. Fix certified answers before computing the proxy
basis and assign any remaining labels lacking bounds a common bottom
sentinel. In particular **only exceptional basis rows can have long
improving edges**. All proxies are lower bounds, so if x replaces b,

    proxy(b) ≤ proxy(x) ≤ x < b.

If the exception set were supplied, forcing its agreement with the
proxy basis would leave a bandwidth-t improving graph, since the
remaining exchanges are induced. Lifting the exact answer of that
minor would miss at most one winner per exception by single-element
exchange. With hidden exceptions the spanner proof has a gap as an
approach to this more general problem. Paths can use an exceptional
vertex even when neither endpoint is exceptional.

## Verification

[Bandwidth.lean](../../LinearMatroid/Bandwidth.lean) checks path composition,
stretch transfer, the layout and proxy inequalities, score boosting
and the numerical ball-growth contradiction. The graph construction,
sampling argument and comparison bounds are written proofs.
[Small tests](../../scripts/check_bandwidth.py) use explicit graphs, check the
packing sum under every row sample on small cases and test paths
on larger fixtures. They also check proxy rounding. They do not
implement the sparse extrema solver or the final matroid solves.
