# A linear comparison algorithm for all splitting columns

[Two-term searches](../exchanges/PAIR_ROUTE.md) allow a target to match a linear combination of two stored vectors when each date splits at most one class into two.

[Many tables on shared columns](TALL_TABLE.md) cost O(n log₂(2 + r/n)) expected comparisons for n columns and r rows in total.

[Leaving out the largest child](LIGHT_QUERIES.md) charges only pairs
across smaller children and gives a logarithmic bound for large tables.

[Three-row tables](TRIPLE_TABLE.md) give an instance-sensitive bound
using the splits where three-row witnesses can add new winners.

[Four released rows](PROJECTION_HOLES.md) suffice to encode arbitrary
pair thresholds, even on two bases with an easy ordinary optimum.

**[Two extra releases](PAIR_ENERGY.md).** After one exact random
projection the pair solver covers all three-row witnesses touching
the sample. A second-moment overlap criterion for arbitrary matroids
now suffices at twelve times the previous threshold.

Take r rows of arbitrary symbols in m columns. Only the priority order
of the columns is hidden. Write D(x,y) for the first column on which
rows x and y differ, with infinity for identical rows. Later is better
when searching for a closest row.

**Theorem.** In expected O(r+m) comparisons on every input we can
build both of the following.

* A tree on the rows. Each edge xy carries D(x,y). The earliest edge
  label on **every** path is D of the endpoints.
* A search structure. Given q external rows, in expected O(r+q)
  additional comparisons return a closest stored row for each one.
  The bound holds for every batch even after fixing the structure.
  Reporting the actual q distances too costs O(m+q) by shared minima.

The distinct finite edge labels give exactly the union of first
differences. Thus by the [two-row reduction](ROW_SPLIT.md), **all
one- and two-row projections in an arbitrary n-element matroid have
their union computable in expected O(n) comparisons**. This removes
the iterated logarithm in [double sampling](TABLE_SAMPLE.md).

The tree stores a lot less information than the explicit pair answers.
For singleton indicator columns, pair answers would sort the columns.
A star centred at the row of the last indicator is a valid tree.

We charge only priority comparisons. We use
[shared extrema](../../THEORY.md#verification-and-sampling) on u keys for
L sets at expected cost O(u log(2+L/u)), zero for an empty batch.
All sets in a batch are fixed before invoking the algorithm. Even a
batch of two-element comparisons can benefit from this bound.

## Why store a search structure?

We want to sample a **constant** fraction of the rows. Knowing all
sample-pair answers would make finding closest sample rows easy.
Instead we recursively build a search structure for the sample. To
search the full collection we first search the sample, then make one
correction using only labels introduced at this level. Deep in the
recursion we still have q queries, but very few labels. Paying even
one comparison per query per level would lose linearity.

First collapse identical rows, attaching duplicates by infinity edges
on return. Searching the representatives suffices. A singleton is
immediate. For now assume we have the tree and search structure for
a nonempty proper sample S of the distinct rows. We explain how to
extend them, then how to afford them.

## Adding one layer

For each row y outside S, find a closest sample row b by one batch
search for all such y. Compute its **departure** j = D(y,b) in one
batch of minima over the disagreement sets. Group these rows by

1. departure j,
2. symbol at j,
3. agreement of their anchors b strictly before j.

Call each group a child. Equivalently it consists of the rows agreeing
with y through j. Indeed no sample row agrees that long. Any other row
agreeing that long has the same best score j, since it matches b up
to j and a better match would improve y too.

Within each child learn every pair answer in one common batch across
children. Build a maximum spanning tree within each child using D as
edge priority. For a child of size l there are at most l−1 distinct
pair labels, since each increases the number of prefix classes. Even
all comparisons among these labels cost O(l²). Join each child tree
to the sample tree by **one** representative-to-anchor edge of
priority j.

**Path proof.** For every prefix of columns the classes of rows agreeing
on that prefix must be connected after removing edges labelled in the
prefix. This is equivalent to the claimed path property. Inside each
child it follows from maximum spanning tree connectivity at every
threshold. If the prefix reaches j, a class meeting this child lies
entirely inside it. For a shorter prefix the whole child is attached
to a matching sample row by its surviving edge. The sample tree already
connects all matching sample rows. Edges can never join different
classes. This proves the invariant at every prefix.

## Searching with only the departure labels

For a query x first find a closest sample row a recursively. The true
score d = D(x,a) is unknown. Find the first disagreement i of x and a
**among just this layer's departure labels**. Return a if none exists.
Otherwise look for the child with departure i, symbol x[i] and anchor
agreeing with a before i. Return a if absent. If present, search only
this child by a tournament. Given contestants y,z with known D(y,z),
prefer z if it matches x at that column, otherwise y. If x disagrees
earlier they tie. This costs no priority comparisons.

Why can we skip all other columns? Suppose y improves strictly on a.
Then y agrees with x through d. It has sample score exactly d, because
a matches it up to d and a better sample match would improve x.
So d is among the departure labels, i=d, and every strict improvement
is in the indicated child. Conversely a spurious hit with i>d is
harmless. Every row in that child agrees with a strictly before i,
so ties a at d. For i=d a matching child improves a. If d is infinite
there is no disagreement. This also covers queries equal to stored rows.

### Grouping and lookup without sorting

For each common departure and symbol, mark the participating anchors
in the sample tree. Include query anchors in the same operation when
searching. We need their components after cutting edges earlier than
the departure i. Prune unmarked leaves and suppress unmarked vertices
of degree two. Each remaining edge represents a path. It survives
exactly when the minimum of its path labels **together with i** is i.
This includes ties. With b marked vertices there are O(b) paths,
since every unmarked vertex left has degree at least three. Singleton
buckets need no tests. The sets for all paths in all buckets can be
submitted together, regardless of overlaps in the original tree.

At a layer of size l, the lookup minima and then the component tests
use O(l+q) sets on O(l) labels, including the sample tree labels.
The two batches cost O(l log(2+q/l)) expected comparisons together.
Search follows just the stored sample chain. For sizes l shrinking
at least geometrically, the sum is O(r+q), for example by bounding
each term by O(l + √(lq)). Child tournaments use already stored
answers. Construction itself uses the same grouping with zero queries.

## Paying for the sample

For r ≥ 16 choose s = floor(r/16) rows uniformly without replacement.
For 2 ≤ r < 16 take a singleton sample directly.

**Small children.** For fixed y the prefix classes containing it are
a fixed nested chain. Give sampled y a child size of zero. If its child
size is at least t, the smallest class in that chain of size at least t
misses the sample. The probability is at most exp(−st/r). Since s/r
is bounded below, the expected child size at y is O(1). Summing over
rows gives E ∑ l² = O(r) over children. Thus learning the within-child
pairs and comparing their labels costs expected O(r+m) in total.

**Filtering the columns.** Building on s rows but all m columns would
charge m repeatedly. Instead sample columns independently at rate 1/2.
Recursively build on S and these columns. Use the resulting tree
including infinity edges. Keep a column c iff some tree edge separates
its endpoints at c and has label at least c. Equivalently there is
a pair differing at c with no earlier sampled difference. Indeed on
the path for that pair some edge differs at c, and every edge label
is at least c. The reverse follows by taking the edge itself.

Keep finite tree labels automatically, and also columns crossing an
infinity edge. For other columns take the latest label among edges
they cross, if any, by one shared maxima batch, then compare with c.
This costs expected O(m+s). The equivalent pair test ignores c's
own coin. Kept sampled columns are exactly the finite first differences
on the sampled columns, at most s−1. Thus the expected number kept
is at most 2(s−1).

Discard this provisional structure. Recursively build again on S and
the kept columns. **Every full first difference on S is retained.**
The tree therefore works unchanged. So does its search structure,
even for arbitrary external queries. If b beats a strictly for x in
the full order then D(x,a)=D(a,b) is retained, and b still beats a
strictly after filtering. Hence any filtered maximiser is valid.
The sample's stored search alone is used for this layer and later
queries. This is why filtering need preserve only pair answers on S.

**Total cost.** The two builds have expected total rows plus columns

    ≤ (s + m/2) + (s + 2s) ≤ (r+m)/2.

The second call may depend on the first, but the bound holds on each
fixed input with fresh coins. Local costs, including the one batch
search of the final sample structure, total expected O(r+m). Induction
proves the claimed comparison bound. Recursive row counts decrease
strictly. Explicit table processing can cost much more in RAM time.

## Certified winners for arbitrary matroids

Fix a reference basis B. For each J ⊆ B with one or two members,
contract B − J and run greedy on all remaining elements. Omit the
contracted rows from its answer. The union H of the answers consists
entirely of genuine winners. Contraction only adds elements to greedy
prefixes, so a rank increase after contraction remains an increase
without it.

Use the [row reduction](ROW_SPLIT.md) with the basis itself among
the candidates. Equivalently supply one parallel outside copy of each
row with its original priority, and ignore the original free rows.
Copies of contracted rows become loops. Singleton winners are recorded
directly. Each additional splitter has a witnessing pair of rows given
by a tree edge inside a common singleton-nomination group. The initial
group identifier precedes all other columns so any edge labelled by
a real splitter lies within one such group.

This gives a Borůvka step whenever H covers a fixed positive fraction
of rank, with no need to guess which pairs matter. In particular one
can use the [rank reduction and filtering argument](../graphic/LABEL_FILTER.md)
on any minor-closed class with such a choice of B on every input.
Two-row coverage is a real restriction. For a uniform matroid of rank
r ≥ 2 whose r cheapest elements all lie outside B, H contains just
the two cheapest. The problem is finding useful coordinates or making
progress when witnesses are larger.

## Checks and limits

[TableRoute.lean](../../LinearMatroid/TableRoute.lean) proves the strict
improvement rule, safety of spurious matches, routing, lifting through
column filtering, the crossing-prefix property and the numerical
recurrence. [TableSample.lean](../../LinearMatroid/TableSample.lean) includes
the tournament and grouping tests. The complete tree construction,
probability estimates and algorithmic composition are paper proofs.

[The prototype](../../scripts/table_route.py) takes extrema oracles and distinct
nonnegative row IDs. Run `python3 -B scripts/check_table_route.py` for direct
checks of every bottleneck and batched searches including external
queries. The test oracles use scans and do not implement the comparison
bound. This solves the projection union. A general matroid winner can
still require a witness larger than two rows.
