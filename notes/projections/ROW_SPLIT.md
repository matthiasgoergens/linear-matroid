# What the union of two-row projections computes

[Parallel classes](PARALLEL_TREE.md) give a graphic model for every
interleaving when the incoming rows have only singleton and pair
circuits after each prefix of the old basis.

**Update.** [Batched anchor search](TABLE_ROUTE.md) solves both
problems in expected O(r+m) comparisons.

Here is a comparison problem without matroid terminology.

* An r by m table has arbitrary symbols, with equality tests free.
  The columns have distinct hidden priorities.
* Visit columns from cheapest to dearest, starting with all rows in
  one class. Each column refines the current classes by its symbols.
* Return the **set of columns that change the partition**. The final
  classes, splitting order and witnesses are not requested.

Equivalently return all columns which are the first difference of
some pair of rows. There are at most r−1 such columns if r is positive.

**Theorem.** In the worst-input expected comparison model this problem
and computing the [projection union](BATCH_REPAIR.md) for t = 2 on
arbitrary matroids reduce to one another with O(r+m) additional
comparisons and linear instance size. In the direction from tables
to matroids, zero additional comparisons suffice. Even a solver just
for rational representations supplied as two bases would suffice
for all abstract matroids. For binary matroids the corresponding
tables can be binary in both directions.

This settles a representation question about the [open two-row
case](UNION_BARRIER.md). The linear size refers to rows plus columns or ground-set
labels. The explicit table may take quadratic space.

[Default nominations](TABLE_ROUNDS.md) give an expected linear
algorithm for bounded Littlestone dimension.

## From projections to one table

Write B for the reference basis, T for the outside labels and M for
the matroid. For each J ⊆ B of size one or two solve on T after
contracting B ∖ J. We only want the union of the winning sets.

First obtain for each row i its cheapest outside replacement wᵢ,
if any. These are minima on |B| fixed sets, taking expected O(|B|+|T|)
comparisons by [shared extrema](../../THEORY.md#verification-and-sampling).
Include all these nominees. A missing nominee is a coloop row and
contributes no new pair winner.

For the pair i,j a column is a nonloop precisely when it can
replace i or j. Indeed its fundamental circuit must hit the pair.
If the nominees differ, suppose wᵢ comes first. It cannot replace
j, so in the two-row projection it is parallel to i. The earliest
column outside this parallel class among the nonloops is wⱼ. Thus
both winners are already counted. No comparison of nominees is
actually required.

Group the remaining rows by **equal** nominee w. For any pair
inside a group the first winner is w. The second, if present, is
the first column x satisfying

    r_M((B ∖ {i,j}) ∪ {w,x}) = |B|.                       (1)

An earlier nonloop outside the parallel class of w would already
fill rank two. Earlier loops and parallel elements do not matter.

For each group and column x give the rows symbols such that (1)
means different symbols. To see why this is possible, contract
K = T ∖ {w,x} in the dual. Each row in the group is a nonloop
since it replaces w in M. More explicitly, the dual basis T can
replace w by i, so K+i is independent. For x distinct from w,
K+i+j is a dual basis precisely in (1). Hence we may use the
parallel classes as symbols. For x = w the symbols are constant
within the group. Combine all groups in a single table by prepending
one known-cheapest group identifier column and ignore its answer.
This gives the claimed reduction even for nonrepresentable matroids.

Over the binary field there is an easier deterministic reduction
with **no** set minima. In basis coordinates [I | A], take the rows
of A and a zero row. Singleton projections ask for first nonzeros.
On any two rows, the first nonzero two-bit vector wins. A second
winner is the first vector outside its span. The three nonzero
linear forms on two bits are the two coordinates and their XOR.
The union of their first nonzeros is exactly those winners. These
are precisely the first differences offered by the two rows and
the zero row.

## Returning to two bases

Encode the symbols in each column by distinct rationals, using bits
for a binary table. Assume r ≥ 1, since zero rows are trivial.
Make an outside matrix A with one initial column w equal to one
on every original row, followed eventually by the m data columns.
In a pair of original rows w wins first and (1) tests inequality
of entries by a two by two determinant. Singleton rows never need
data. This already realises the refinement problem.

To insist that A itself is a basis, choose k so that there are at
least m nonzero non-unit bit strings of length k. One can take
k = O(log(m+2)). Insert k early code columns immediately after w
and append r−1 late columns. Add k+m rows, making A square.

| Rows | w | Early code | Data | Late |
|---|---|---|---|---|
| r originals | 1 | zero | given table | zero first row, then identity |
| k auxiliaries | 0 | identity | zero | zero |
| m auxiliaries | 0 | distinct nonzero non-unit codes | identity | zero |

The auxiliary rows on code and data form an invertible block.
The original rows on w and late form another. Thus A is invertible
over either field. Every pair involving an auxiliary row already has
rank two before data, since its early vectors are nonzero and
nonproportional. No data winner is added or lost. In [I | A] both
halves are bases, the early and late orders are fixed and only
data comparisons require queries.

## An obstruction to fixed row-pair lists

Could a sparse graph of row pairs witness most splitting columns?
Take r = 2^k binary rows indexed by vectors in k dimensions. Use
all r−1 nonzero linear forms as columns and r data columns, one
singleton indicator per row. For any nonzero direction d put all
forms orthogonal to d first, followed by the data in any order,
then all other forms. Before the data, classes are exactly the pairs
{v,v+d}, since the common kernel of the early forms is the line
generated by d. At most k−1 early forms split classes, since each
useful form increases linear rank. Exactly r/2 data columns split,
each witnessed by just its own pair. No late form splits.

For a fixed graph with e edges, uniform d gives e/(r−1) expected
data witnesses. Each edge belongs to exactly one direction. The same
holds for random graphs chosen independently of priorities with e
replaced by its expectation. Hence constant-fraction coverage on
all these orders requires Ω(r²) expected pairs.

If the algorithm determines each listed first difference explicitly,
there is then an Ω(r log r) comparison cost on the **same table**
with all data first in uniform order. Each edge reports the cheaper
endpoint. To see the entropy bound, expose the order of vertices one
vertex at a time in some fixed enumeration. Conditional on the earlier
relative order, the next vertex has a uniform insertion slot. Among
i earlier vertices with a neighbours of the new vertex, its incident
answers specify one of a+1 intervals. For a direct lower bound choose
the enumeration with many vertices having Ω(r) earlier neighbours.
Indeed in any enumeration the earlier-neighbour counts sum to e,
so this holds for Ω(r) vertices when e = Ω(r²). For each such vertex
at least a of the i+1 slots lie in distinct intervals of positive
probability. The entropy is minimised when all but one interval have
one slot (transfer slots from smaller to larger intervals by concavity).
It is thus at least a log₂(i+1)/(i+1). Conditioning on the earlier
order only decreases entropy relative to conditioning on earlier edge
answers. Sum by the chain rule. For a random graph of quadratic
expected size, a quadratic-size realisation occurs with constant
probability, and the data order is independent of it.

This is an output restriction. On the data-first orders the desired
union just omits the last data label and every form. It takes a
maximum scan under that promise.

## Checks

[RowSplit.lean](../../LinearMatroid/RowSplit.lean) proves the dual signature
test from rank axioms and the first independent column criterion after
a nonloop in rank two. The reduction, padding and graph lower bound
are written proofs. [scripts/row_split.py](../../scripts/row_split.py) implements the rank
tests and padding. It uses direct scans for first nominees and a
known order for the refinement oracle.

Run `python3 -B scripts/check_row_split.py`. It checks all 117,480 choices
of labelled rank-three matroid on six elements, reference basis and
outsider order, 1,000 padded tables over the binary and five-element
fields, and the direction construction up to 64 rows.
