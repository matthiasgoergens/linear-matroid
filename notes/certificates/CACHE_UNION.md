# Open only blocks containing a pilot winner

[Pooled thresholds](THRESHOLD_POOL.md) now reach linear comparisons for n rows at the full blocker scale without any incidence condition.

Suppose a key can compete in many different requests. When a group
of keys loses in one request, some of them may still be needed by
a joint allocation. Here is an exact way to identify which groups
to reopen. It permits a cache shared by a changing family of matroid
unions, even when later requests depend on all earlier answers.

## A two-solve lemma

Work in a fixed strict cheap-first order. Let U be the union of
any selected rows, each a matroid on the same keys. Cover the
nonloops of each row by blocks, allowing overlaps. Cache the greedy
basis of each block in its row. Put all these representatives into
one set C, including a key only once regardless of multiplicity.
Selected rows retain **all** their original incidences with C.

1. Solve U restricted to C, obtaining F.
2. Open every selected block whose cached basis meets F. Solve U
   restricted to C together with all the keys of the opened blocks.

**The second answer is the full greedy basis of U.** For a full
winner x outside C, let J be the members of F cheaper than x.
They form a basis of the cheaper part of C. Since x wins even
against all cheaper keys, J plus x is independent in U. Colour it
by rows, with x in row i. Let A be the other keys assigned to i.

Take any block of i containing x. Its cheaper representatives span
x in that row. Since A does not span x, some cheaper representative
y is outside the span of A. If y were outside J, replace x by y
in the colouring. This contradicts maximality of J among cheaper
representatives. So y belongs to J and opens the block. This proves
containment of every winner, which suffices by restriction monotonicity.

For example let two unit rows each accept the same pair x,y with
x cheaper. Both caches hold x. One copy of x wins the first solve,
opening both blocks and recovering y. It would be wrong to open
only the block to which a chosen colouring assigned x.

[Lean](../../LinearMatroid/CacheUnion.lean) checks the exchange step
using an explicit colouring predicate, the closure test for adding
an element, and the two prefix properties above. It also checks
the block work bound. The greedy prefix reductions and the following
comparison bounds are written proofs.

## A reusable cache

Assume bounded row rank d, live keys subject to permanent deletion,
and blocks of size at most B. A block can be shared by any rows
whose restrictions there agree. Count it just once. Assume each
key occurs in at most D blocks. We also allow a public set of core
keys of arbitrary incidence, always included directly in C and
excluded from the blocks.

Initialise all caches in expected O(n + number of blocks)
comparisons by [batched bases](../batches/BATCH_BASES.md).
After deleting a set F' recompute just the caches containing a
deleted representative. Other answers persist by restriction.
This costs O_d(BD |F'|) by direct greedy selection, since one can
find each next unspanned minimum by a scan. The same bound with
|F| pays for the number of keys opened by the two-solve lemma.
The first solve has rank at most the final rank r. Thus a joint
query costs expected

    O_d(number of selected blocks + core size + (P+BD) r)

by [repair from the empty mask](../repair/SAMPLE_POTENTIAL.md)
on each of the two restrictions. Here P is the usual repair price
from [double sampling](DOUBLE_SAMPLE.md). The solver is applied
to the union, so it need not be a minor of any individual row.

For separate greedy answers simply retain the representatives
and core in each row. Every row winner survives in each block
containing it. One batch costs expected linear comparisons in
the number of distinct retained keys plus the number of rows.
The cache works conditionally on every past history. All structural
search, including finding a suitable cover, is free.

## Linear comparisons at the full blocker scale

Use the [revalidation problem](REVALIDATE.md) with m ≤ n rows,
clean load b outside e exceptions, and h hidden blockers. Set
t = max(1,⌈log₂ P⌉). Suppose BD ≤ P and we have

* O(n/t) core keys and O(n/t) shared blocks,
* at most a constant number of additional private blocks per row.

Run ordinary [collision sampling](COLLISION_LISTS.md) with doubling
rates ending at 1/2, using the [bounded-rank extension](DOUBLE_SAMPLE.md#collision-sampling-for-matroid-rows).
For P ≤ 2 the trivial O(m) error bound suffices. At each round
use the two solves for the pilot, permanently remove its answer,
refresh the cache and query the surviving rows separately. This
produces exactly the original transcript. The expected number of
wrong rows is O(R), where R = n/P + e + h. Expected comparisons are

    O(n + P(e+h)).

Indeed with mⱼ active rows and pilot rank rⱼ the comparison bill
is O(n/t + mⱼ + P rⱼ) per round in conditional expectation given
the state and sampled rows. The cumulative collision proof gives
E Σ mⱼ = O(PR) and E Σ rⱼ = O(R). There are at most t rounds.

**Plain incidences.** It suffices that the total number I of
nonloop incidences is O(n√P/t). Take B = D = ⌊√P⌋. Put keys of
degree greater than D in the core, at most I/D keys. Partition
each remaining row arbitrarily into full B-blocks and one possible
short private block. The I/B bound counts all full blocks even
without sharing. This permits superlinear incidence and a linear
number of unresolved rows simultaneously.

**Dense rectangles.** For unit rows one block can serve an arbitrary
set of rows containing it. Thus a union of O(n/t) complete bipartite
graphs with at most B keys each and key overlap at most D works,
plus the core and private blocks. The number of row endpoints is
unrestricted. For example give each of n/t groups of t rows a
private shared block, then let any other rows also use arbitrary
subsets of the groups as whole blocks. Only the key side counts.
Blocks may overlap without making extra copies of a key in U.

**Exact application.** For fundamental cocircuits with distinct
clean minima except e rows and H avoiding the reference, predict
by the union of the answers and repair as in [double sampling](DOUBLE_SAMPLE.md#application-to-arbitrary-matroids).
This gives the same comparison bound for an exact optimum.
The cover need only hold on rows left after the ordinary nomination
pass. The argument does not supply such a cover on an arbitrary
reference.

## Finding a small incidence set by comparisons

For unit rows we can also start with a dense input. Supply one
cutoff key per row, for instance its reference basis member. Assume
every nonempty clean row has its clean minimum at or before the
cutoff, and the number of incidences at or before these cutoffs
**outside H** is O(n) in total. No degree bound is required on H.
Use a comparison cell for each eligible key strictly cheaper than
the cutoff. Apply [cell spanning](../batches/CELL_SPAN.md) with
a partition matroid allowing P cells per key. Include equalities
by identity separately, or count them in the cap by contracting
those cells first. For repeated cutoff labels use one cell with
all its known row occurrences, pulling the rank back along this
coverage map. The resulting function is integral and submodular.

The active rank including equalities is O(n+Ph). Discard every
key reaching the cap. There are O(n/P+h) such keys. For every
other key the span must disclose every hit, since the whole active
class is below capacity. Retain these hits. At most b times the
number of discarded keys additional nonexceptional rows lose their
clean minimum. All other clean answers persist. With I = O(n+Ph)
remaining incidences the same block construction costs O(n+P(e+h))
since t/√P is bounded. The algorithm needs neither h nor the
implicit constant. In the fundamental application take the reference
members as cutoffs. This allows a small set of outsiders to improve
arbitrarily many exchanges.

The [regression](../../scripts/check_cache_union.py) checks the two
solves and cache refresh on 128,000 choices of surviving keys and
selected rows in random binary families. In 3,571 cases the first
restriction omitted a winner.

[Screening edges](../batches/EDGE_SCREEN.md) permits a fixed power of log P clean hits per row on average and exceptions on either side.
