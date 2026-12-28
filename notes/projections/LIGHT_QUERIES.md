# Leaving the largest child out of three-row searches

In [three-row projection](TRIPLE_TABLE.md), a split of a thousand
rows into 999 and 1, together with one external row, used to cost
about a thousand rows of work. **One external query suffices.** It
searches the original table, which all the splits share. This works
in abstract matroids, even when each column uses a different alphabet.

As before let B be a reference basis, T the outside columns with
strict priorities, n = |B| + |T| ≥ 1. Compute the union U₃ of greedy
answers on T after contracting B − J for every |J| ≤ 3. Use parallel
copies to include the released rows as candidates if desired.

## Bound

Group rows by singleton nominee w. In the [pair table](ROW_SPLIT.md)
of G_w, row pairs with first difference z return w then z. A split
at z partitions rows agreeing strictly before z into children by
their symbol at z. Augment its children with the entire group G_z
as one extra child if nonempty. Ignore splits with fewer than three
augmented children. At each remaining split set aside a largest
child H. Call the others light. Define

    l = number of light rows
    p = number of unordered pairs of light rows in different children
    L = sum of l,     P = sum of p.

Every light row has a partner, so L ≤ 2P. With t distinct finite
pair-table edge dates, expected comparisons on each fixed input are

    O(n log₂(2 + P/n) + min{L, t log₂(2 + n log₂(2n)/t)}).

Take the t term as zero when t = 0. One can interleave the two
discovery methods below, stopping at the first to finish. In
particular P = O(n) gives linear comparisons. Any polynomial in
log n times n gives O(n log log n) asymptotically. Neither the
parameters nor a representation need be supplied.

In a binary matroid each active split has two original children
of sizes a,b and an extra child of size g_z. Its charge p is the
product of the **two smallest** of these three sizes. If all dates
that split rows have g_z ≤ d then P ≤ d |B| log₂(2|B|), by charging
the smaller original child. Each row lies on the smaller side at
most log₂ |B| times since the class size at least doubles upwards.
This allows arbitrarily large groups at other dates. A binary comb
with one leaf splitting off at each date and one extra row per date
has P linear, whereas the [earlier row budget](TRIPLE_TABLE.md)
is quadratic. For example use rows with common first bit 1 and
distinct later unit bits, and a second copy of each later unit
without the common bit. The balanced example in the
[binary check](../../scripts/check_centroid_queries.py) has P of order n log n
and a new winner at every internal node.

## One search per light pair

By the [triple lemma](TRIPLE_TABLE.md#which-triples-matter), every
new winner comes from three different augmented children of some
split. Every pair across those children returns w,z. In particular
every such triple starts with w,z, since the first two independent
winners can be extended by a reference row and hence occur on a
pair. Only the third position is in question.

Triples entirely among light children are easy. For each light i
fix i by contracting its nominee and dropping its reference row.
Use a two-row table on all light rows from other children. They
now all nominate the other member of {w,z}. This follows by the
[fixed-row identity](TRIPLE_TABLE.md#two-ways-of-fixing-one-row).
The tables use 2p rows in total. Even same-child pairs inside such
a table are safe since each answer comes from a genuine release.
Batch all tables with one artificial first column of table IDs,
making omitted columns constant. One can skip these tables entirely
if there are only two light children.

For each light pair i,j from distinct children we now want all
third winners as k varies over H. If H = G_z, both i,j belong to
G_w and the [previous query](TRIPLE_TABLE.md#the-other-mixed-search-uses-one-query-per-pair)
applies. Otherwise use the following query against the **whole**
stored table of G_w. All that we need of H is one representative h.

Let C consist of *all* rows in G_w with h's symbol at z, including
rows that may have separated much earlier. For each x other than
w,z form

    A_x = {k ∈ C : B − {i,j,k} + {w,z,x} is not a basis}.

The query symbol at x is the ordinary G_w symbol of any row in
A_x, or a fresh symbol if empty. Use h's symbols at w,z. Set the
artificial group identifier to w. No price comparisons enter the
construction.

**Symbol lemma.** A_x is exactly the intersection of C with one
ordinary x-symbol class, or is empty. Work in the dual with
K = T − {w,z,x} contracted. Each stored row k in C forms a basis
with x,z since k replaces w. The pair i,j forms a basis with x
since their projection returns w,z. The rows of C are on the line
spanned by k,x by the z-symbol test.

If k fails the completion test it is spanned by i,j. The flat of
i,j contains k but misses x. It cuts the line of k,x in precisely
the parallel class of k. Indeed any other independent point there
together with k would span x. The same is true of the flat of k,z.
Thus for l in C, failure is equivalent to dependence over k,z,
which is the ordinary x-symbol equality with k. This uses only rank,
including when i or j belongs to G_z.

**No spurious results.** For k in H the first mismatch is exactly
the third winner, with infinity for no winner. Hence the query
agrees with h through z. For any other row of G_w outside H the
first mismatch is at or before z and equals its first difference
with h. This is already in U₂. Ask for just one closest stored row.
Every earlier mismatch occurs between that closest row and a stored
row, so it too is already in U₂. The same argument works if there
is a perfect match. This proves both safety and coverage.

## Charging large tables logarithmically

Write F(m,q) = m log₂(2 + q/m) for m positive. The shared extremum
bound charges O(F(m,q)) expected comparisons for q sets on m keys.
The [table search](TABLE_ROUTE.md#grouping-and-lookup-without-sorting)
actually charges O(F(r,q)) for q closest-row searches on r stored
rows, before reporting distances. At geometric layer sizes r/2^j
the logarithm grows by at most j, and F increases with its first
argument. Report the distances by shared minima. Thus all external
queries cost O(F(n,P)) after building the original tables.

Here is a useful extension. **Even building the splitting tree on
R rows and m columns costs O(F(m,R)) expected comparisons** for m ≥ 1
if no subsequent searches on that large tree are needed. Collapse
duplicate rows, reattaching them by infinity edges. If R ≤ m use
the ordinary algorithm. Otherwise sample m rows uniformly. Build
the standard search structure on the sample and use one search,
departure and grouping batch on all other rows. This costs O(F(m,R)).
Each query child is a sample-free prefix class. For any row the
chance its child has size at least u is at most exp(−mu/R), by
considering its smallest prefix class of size at least u. Give
sampled rows size zero. The expected sum of squared child sizes
is therefore O(R²/m). Obtain all pair labels within children by
one minima batch. Then compare all distinct labels within each
child by a second batch, since a child of size b has fewer than b
finite labels. Jensen gives O(F(m,R²/m)) = O(F(m,R)). The usual
tree assembly now uses no further comparisons. This pays for the
internal tables with R ≤ 2P and at most n+1 columns.

## Discovering the light rows

Both methods start with the two-row trees in expected O(n)
comparisons. Include infinity edges for duplicates. At a date z,
a split consists of a connected component using edges dated at
least z, containing at least one z-edge. Its original children are
the components after cutting the z-edges. Their roots can be taken
from the endpoints of those edges. The grouping of z-edges and
of their endpoints into children takes one linear-size batch of
[compressed path minima](TRIPLE_TABLE.md#locating-the-splits-without-sorting)
using both weak and strict thresholds. For strict tests omit z
from a path only after rejecting paths containing z itself.

**Direct method.** Heapify incident edges by latest date first.
Explore the original children from their roots using only edges
strictly later than z. Count G_z as a further list if present.
Enumerate one new vertex per unfinished child in each round,
dropping exhausted children. Stop with one child remaining, which
must be largest (ties are harmless). More precisely finish a whole
round before checking, and if all finish together choose any of
the last tied children. Each partial traversal costs O(1) amortised
per vertex produced. Pause immediately on discovery, before scanning
the new vertex. Each successful incident heap test is a tree edge
to a new vertex or back to its parent, and at most two failed tests
per success plus one per started heap are needed. The largest child
has produced at most one more vertex than the second largest. Thus
the cost beyond the trees is O(L).

**Centroid method.** This alternative avoids walking a long list
per split. Recursively remove a centroid of each tree, leaving
components of at most half the size. For each vertex i obtain the
path minimum D(i,c) to each of its centroid ancestors c, with
D(i,i) = infinity. This uses O(n log(2n)) sets on just t dates,
ignoring infinity. For a z-edge find the shallowest ancestor c of
one endpoint with D ≥ z, using one more batch of that size on
the same dates. This is the first centroid removed from its split:
until a centroid in the connected split is removed all its vertices
stay together. Thus all split vertices descend from c.

Among the descendants i of c, those with D(i,c) = z are exactly
the visible children, meaning all original children except the
one containing c. Group them by symbol at z. Dates strictly later
than z give the missing child, of unknown size h. We already have
its representative c. Include G_z among the visible children
if present. Let d be the largest visible size.

Use [batched submodular spanning](../batches/SPAN_BATCH.md) with centre z.
For this split give each date the multiplicity of descendants at
that distance from c. Use the weighted sum truncated at d. Include
one public infinity key after every finite date. Sum functions for
splits with the same centre z. The functions are monotone integer
submodular since truncation only reduces later increments. A spanning
answer preserves every summand separately. Thus if h < d it recovers
every date with positive multiplicity above z, hence all members of
the missing child. Otherwise it certifies h ≥ d and we set that
child aside, never needing its other members. The sum of values
min(h,d) is at most L, since the smaller of the two sizes is paid
among the light children even at ties. This batch costs O(F(n,L)).
Together with the ancestor minima and the query bounds this proves
the stated estimate.

## Checks and scope

[Lean](../../LinearMatroid/LightQuery.lean) proves the flat intersection
and symbol equivalence, departure and elementary budget lemmas.
The structural and expected comparison bounds are written proofs.
The [abstract check](../../scripts/check_light_queries.py) tests the union, symbol
extension and both choices of largest child against greedy. The
[centroid check](../../scripts/check_centroid_splits.py) tests ancestor lookup
and capped recovery against graph walks. These use oracle batches.

The [binary prototype](../../scripts/check_centroid_queries.py) uses a simpler
specialisation. For every i and group centroid ancestor c with
D(i,c) = z, query i XOR k for every k in G_z against the full binary
table including zero. One of the two endpoints of every split pair
has that distance to their first separating centroid. The query
against the other endpoint gives the first nonzero of the triple
XOR. Every finite first nonzero of a sum of at most three rows is
a genuine projected winner, and every projected winner has such a
separating linear functional. This variant costs O(n log log n)
asymptotically for bounded g_z on splitting dates, but may issue
more queries than the abstract algorithm.

Three large children at one split can still give quadratic P. The
result does not establish unrestricted linear projection or a
universal lower bound on the number of certified winners.
