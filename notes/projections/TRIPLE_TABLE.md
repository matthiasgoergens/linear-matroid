# Three released rows via two kinds of table search

[Leaving out the largest child](LIGHT_QUERIES.md) charges only pairs
across smaller children and gives a logarithmic bound for large tables.

Fix any basis B, outside set T and strict cheap-first order on T.
Write F(J) for greedy on T after contracting B − J. We want the
union U₃ over |J| ≤ 3. Here is an instance-sensitive algorithm for
arbitrary matroids. It includes a way to skip expensive searches
and still get certified progress when all labels compete.

**First bound.** Group the rows i by singleton nominee w, the
cheapest replacement for i in T. Ignore rows without a nominee.
For n = |B| + |T| and group sizes g_w, we can compute U₃ in expected

    O(n + Σ_w g_w²)

comparisons. The quadratic term counts pairs, even though we are
looking for witnesses on triples. The sharper bound below can be
linear even with a single group of linear size.

## Which triples matter?

Use the [two-row algorithm](ROW_SPLIT.md). Within each group G_w
there is a table whose first difference D(i,j) is the second winner
after w, or infinity. A split at z divides rows agreeing strictly
before z into children by symbol at z. The first difference of two
rows in different children is z. There can be many splits at one z.

Suppose x in F({i,j,k}) is absent from U₂. Then the triple has
three winners in order w,z,x and **all three pairs return w,z**.
Indeed, in the rank-three projection any independent prefix of
greedy winners of size at most two can be extended by a reference
row. Contracting that row preserves those wins by independence
over the row and the span of previous winners. Thus x must be
third. Contracting any one row leaves rank two on T and its two
winners persist on releasing it. Neither can be x.

Every row in the triple has a nominee among w,z. At least one
nominates w since w is a nonloop. Two cannot nominate z since
their pair would miss w. There are just two cases.

* **Internal.** All three rows are in G_w, in three different
  children of the same split at z.
* **Mixed.** Two rows are in different children of this split,
  and the remaining row belongs to G_z.

In a binary matroid every split has two children, eliminating
the internal case entirely. Even in an abstract matroid no split
of degree two needs work unless its date is a singleton nominee.

## Two ways of fixing one row

Fix a row i with nominee w. In every release containing i, w wins
by monotonicity. Contract w and use B − i as basis of M/w. Releasing
the other rows gives precisely the old answer minus w, since greedy
may contract a known winner. This identity holds on T with w removed.

For an internal split of size s, keep its two largest children aside.
For each i in every other child, fix i as above. In M/w all rows
in the other children nominate z, by their old pair answers with i.
Run a two-row table on just these rows. This covers every internal
triple of interest, since one of its rows is an available pivot.
The row cost is

    I = Σ_C |C|(s−|C|)    over children C other than the two largest.

For a mixed split, one option is to fix each k in G_z and contract z.
All s rows of the split now nominate w, since each old pair with k
had distinct nominees. Use a two-row table on the s rows. This
costs s g_z rows. We may also test same-child pairs here since every
answer still comes from a genuine triple.

All these tables share column priorities. Give each its own symbol
in one artificial first column and make its omitted column constant
within the table. One [tree construction](TABLE_ROUTE.md) handles
the whole batch, with no charge per table for scanning T.

## The other mixed search uses one query per pair

There are P unordered pairs crossing children of the split. When
P < s g_z, make each such pair i,j an **external query row** in
the original two-row table of G_z. Reuse that same stored table
across all splits and all groups that need z. This is what avoids
multiplying P by g_z.

For a column x define the query symbol to be the set

    {k ∈ G_z : B − {i,j,k} + {w,z,x} is not a basis}.

Here and below the three inserted labels must be distinct. Encode
the stored symbol of k by its entire class within G_z at x.
The query set is either empty or exactly one such class. Thus
the first difference with k is the third greedy winner, if any.
Indeed w,z both win by monotonicity and no earlier third winner
could precede z, since all three pairs return w,z. For the last
fact the mixed pairs have distinct nominees and the same-group
pair splits at z. Any two early winners extend by a row as above.

**Proof of the symbol rule.** At x=z all stored symbols agree.
At x=w they also agree since no k in G_z can replace w, which
is cheaper than z. In either case the query is the entire group.
Otherwise work in the dual with basis T and put

    K = T − {w,z,x},    U = T − w.

Both i and w raise rank over U. Every k in G_z lies in the closure
of U and raises rank over K+w. Stored equality between k and l is
dependence of l over K+w+k. We can drop w here or replace it by i
without changing the test, because both raise rank even over U+k+l.
A query failure at k says k is spanned by K+i+j. As k raises rank
over K+i, the sets K+i+j and K+i+k have the same closure. So a
second row l fails exactly when its stored symbol equals k's.
This argument needs no representation or intersection point added
to the matroid.

For each query ask the table for a closest stored row a, maximising
the first difference, and obtain that difference by shared minima.
Every other finite first difference with k is either the reported
one or the first difference of a and k, already in U₂. Indeed if
the query agrees longer with a, the same mismatch with k occurs
at a. This works even for an identical closest row. No distances
between two external queries are requested.

## Locating the splits without sorting

For a split define its work to be

    W = I + min(P, s g_z).

**Sharper theorem.** The expected comparison bound is O(n + Σ W)
over all splits. In particular I ≤ 2P by counting oriented crossing
pairs, and each within-group pair crosses at most one split. This
proves the first bound. Sorting T is also available as a fallback.

The two-row tree for each group has path minimum equal to first
difference. Attach duplicate rows by infinity edges. At date z
consider the components after removing edges earlier than z. Those
containing z-edges are exactly the splits at z. Cutting their
z-edges gives their children. We do not explicitly build the whole
hierarchy.

1. For each finite z in each tree mark the endpoints of z-edges.
   Compress the subtree connecting them by suppressing unmarked
   degree-two vertices. Test each compressed path for any earlier
   edge by one minimum including z. These are O(n) sets altogether
   since every edge marks just two endpoints at one date. One
   batch tells us which z-edges are in the same split. A single
   z-edge means two children. Skip such splits if g_z = 0.
2. At each vertex heapify incident edges by date, latest on top,
   in linear total comparisons. From a known z-edge explore its
   component once, traversing each incident heap only while the
   date is at least z. The successful heap tests visit just the
   two ends of the internal tree edges. Failed tests cost at most
   two per success plus one per vertex. Thus O(s) comparisons
   recover all children, without learning the order inside them.
3. Every explored split has W ≥ s/2. Indeed P ≥ s−1, and if there
   are at least three children even one pivot in a smallest child
   contributes at least s/2 rows. Choose the cheaper mixed method
   and batch the resulting requests as above.

For example, a binary group splitting only at dates never nominated
by singletons costs nothing beyond the initial tree, regardless of
height. A balanced binary tree with one extra singleton row per
split at distinct dates can still cost order n log n by this bound.
We have no unrestricted linear bound for U₃.

## Keeping only useful projections

To certify true winners, include an outside parallel copy of each
reference row at its own price, as in [two-row certification](TABLE_ROUTE.md).
Any subset of the split searches is safe. In particular with a
linear budget one can retain all splits up to any fixed size, or
prioritise splits by their date multiplicities and stop exploring
after linear total visits. Include U₂ throughout. Comparisons then
cost expected O(n), and all winners witnessed at completed splits
are covered. No universal positive fraction is proved. In the
outside-only formulation projected winners need not win globally.

[Lean](../../LinearMatroid/TripleTable.lean) proves the dual symbol rule
from rank axioms, the closest-row coverage lemma, the pivot choice
and a budget inequality. The split extraction, reduction to the
tables and overall comparison bound are written proofs.
[Regression](../../scripts/check_triple_table.py) compares the complete union to
direct greedy on the Vámos matroid and random binary matrices. It
uses a reference tree for the first groups and the table routine
for the new searches, with extrema oracles. It does not measure
the comparison bound.
