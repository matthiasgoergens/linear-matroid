# Four released rows can test arbitrary graphs

[Pair thresholds](../lower-bounds/PAIR_PILOTS.md) take expected O(n log log(4+n)) comparisons for arbitrary graphs, giving the same bound for two-comparison certificate detection.

[Leaving out the largest child](LIGHT_QUERIES.md) charges only pairs
across smaller children and gives a logarithmic bound for large tables.

[Three-row tables](TRIPLE_TABLE.md) give an instance-sensitive bound
using the splits where three-row witnesses can add new winners.

The [two-row union](TABLE_ROUTE.md) takes expected linear comparisons.
Here is a benchmark for going further.

**Theorem.** Give each target x its own arbitrary graph on a shared
set of keys. Ask whether any edge has both endpoints cheaper than x.
One call to the four-row projection union answers all these questions,
with linear ground-set size, no preprocessing comparisons and at most
one original comparison per simulated comparison. The input matroid
is supplied as two disjoint bases. On this very family **ordinary
optimisation takes deterministic linear comparisons**.

More generally k-key [thresholds](../lower-bounds/PAIR_CERT.md) reduce to k+2 rows.
At three rows the construction already handles graphs whose edges
form a matching per target and are disjoint between targets. For
example, colour the edges of a bipartite graph by a Latin square.
Which colours have an edge whose two endpoints precede the colour?

These are reductions. No superlinear lower bound for the pair problem
is known to us. Conversely a linear four-row algorithm would give
the short-certificate filter of length two after arbitrary transcripts.

## A union of maxima

Start with a family of R-element subsets of X, called holes, no two
sharing R−1 elements. Add two disjoint R-element padding sets P and Q.
On this ground take D of rank R with rank function

    r(S) = min(|S|, R) − [S is a hole].

This is a sparse paving matroid. The only possible loss of diminishing
returns below saturation would be an (R−1)-set S where adding x
completes a hole but adding x to a larger set still increases rank.
That larger set would have to be another hole containing S and missing
x, which is forbidden. Unit increments and zero rank at the empty set
follow directly (R ≥ 2).

Take D's dual and give every variable in X a parallel copy. Supply

    reference basis B = X  ∪ Q
    outside basis   A = X' ∪ P.

Indeed on identifying copies their complements in the original ground
are P and Q, both bases of D. Scan P first and then X' in **reverse**
input order. Place B last if the solver also scans released rows.

For every J ⊆ B of size at most R contract B − J and scan A greedily.
Take the union over J. **The variable copies returned are exactly the
input-order maxima of the holes.**

To see this, just before scanning x', identify the copies with their
originals. Let S be the contracted rows together with all labels
already scanned, including rejected ones, and L its complement.
All padding P has arrived, so L ⊆ J. If x is present it cannot win
again. Otherwise the dual rank increment is

    1 + r(L − x) − r(L).

Since |L| ≤ R, this is positive exactly when L is a hole. Then J = L
and x was the first copy scanned from that hole. Conversely release
the hole itself and its first copy wins. This also explains why
releasing padding Q cannot produce false positives. Every p in P
wins somewhere by releasing a single q in Q, since P − p + q is
a basis of D.

## Encoding arbitrary graphs with one extra row

Use disjoint roles for targets and keys. Put one triple {x,u,v} in
the family for each allowed edge uv of target x. In the matching
case above these triples already satisfy the intersection condition,
so use R = 3 directly.

For arbitrary graphs number the n originals from 0 through n−1.
Append to each triple a tag indexed by the sum of its three numbers.
**Reuse the same tag for equal sums.** Two distinct triples sharing
two labels differ in sum, so the resulting four-sets share at most
two labels. Fewer than 3n tags suffice even with cubically many
edges. Put all tags before all originals in input order, hence last
among the copies in the scan. A target is returned exactly when it
is the maximum of at least one of its triples.

For k keys use (k+1)-sets and the same trick. Pad smaller nonempty
key sets with shared cheap keys as needed. The size is linear for
fixed k. Even for growing k the tag index can be taken modulo the
number of originals after padding, since changing one label cannot
preserve the residue. The Lean proof uses ordinary sums. For that
version give a tag of sum s the numerical code (k+2)n − s, distinct
from every original code, and give padding fresh larger codes. All
holes then have equal code total. Codes are public and independent
of weights.

## Why ordinary optimisation avoids the question

Even for arbitrary weights on both bases, keep the cheaper member
of each parallel pair. The remaining problem is dual to choosing
a maximum basis of D. Find the R heaviest labels by selection. If
they form a hole, exchange the lightest of them for the heaviest
remaining label. This gives a basis by the intersection condition
and incurs the smallest possible loss of any nonempty exchange.
Thus even growing R costs linear comparisons. In the special scan
order above with B last, A itself is optimal.

[ProjectionHoles.lean](../../LinearMatroid/ProjectionHoles.lean) checks the
rank axioms for constant-code holes, the tagged construction given
the code and size conditions, and the union and maxima equivalences
using the shifted dual rank formula after identifying copies. The
two-basis realisation, code allocation and optimisation bound are
paper arguments. [Direct regression](../../scripts/explore_projection_holes.py)
checks the entire union by greedy scans on small inputs.
