# One returning triple per block can carry the sparse binary problem

In [block elimination](SUPPORT_ELIMINATION.md) a two-row boundary
returns at most one nonsingleton, a pair. On three rows just one
returning triple already suffices to encode the entire sparse binary
problem, even though all the private projections are graphic.

Fix any constant distance D. Use binary matroids in basis coordinates
[I | A]. The following linear comparison bounds are equivalent,
either deterministically or in expectation on each strict order.

* O(rows + columns) when A has at most three ones per row and column.
* The same bound with **all** the following restrictions on A.
  Each column has exactly three ones. Every row has two or three.
  Two columns share at most one row. Rows of degree three have
  pairwise distance at least D in the bipartite incidence graph.
  Each column contains at least two rows of degree two.
* O(rows + columns + wires) when A is computed by any given XOR
  circuit, by the [sparse circuit reduction](../certificates/TREE_EMBEDDING.md).

This is a reduction between open upper bounds. It rules out using
the distance condition alone to avoid the sparse case. It gives no
superlinear lower bound. D must be fixed for linear size.

## First make all degrees three

Given a subcubic bipartite incidence graph, take three copies and
three copies with shores reversed. For each original vertex of
degree j, link its copy i to its reversed copies i through i+2−j
modulo three, using no links when j = 3. Each side gains exactly
3−j neighbours without parallel edges. The first copy is an induced
subgraph. Recover it by contracting every other unit row and deleting
every other column. Empty graphs are harmless.

## A private triangle

For each column with neighbours p,q,r take fresh private rows u,v,z
and replace the column by three new columns

    a = p + u + z,     b = q + v + z,     x = r + u + v.

The private projection on u,v,z has only pair supports. Give z,a,b
public early prices and u,v public late prices. In this projection
the local winners are z,a,b. Contracting them sets z to zero,
identifies u with p and v with q, and sends x to p+q+r.
Delete u,v. The old row labels survive unchanged. This is simultaneous
across blocks since the three contracted vectors project to a basis
on their own private coordinates. In particular the new x is the
only surviving column needed per block.

Thus the original instance is a labelled minor. To simulate a solve
place contracted labels before the input and deleted labels after it.
The greedy decisions on the middle labels are precisely those in the
minor and every comparison involving a dummy is free.

## Repeat

The old row degrees are unchanged. New rows have degree two and
the three new columns in a block meet pairwise in distinct private
rows. Columns from different blocks can only share an old row, and
each contains just one old row. These conclusions hold even if the
original instance had identical columns.

Within a block any two distinct old neighbours are at distance four
via their new columns and the shared private row. Travelling between
blocks requires an old row. Consequently distances between old rows
exactly double, including infinite distances. No new degree-three
rows appear. After t ≥ 1 repetitions the degree-three rows are at
distance at least 2^(t+1), with isolated components allowed. The
number of columns triples each time, adding three rows per old
column. The cost is a constant factor for fixed D.

The last round alone partitions the instance into private triangles
and boundary rows. Even the full incidence graph has degeneracy at
most two. Peel the last private rows, then the last columns, then
the old rows. In particular an empty degree-three core does not
suffice to make the reduction to the two forest routines automatic.

## Checks

[Lean](../../LinearMatroid/TripleBoundary.lean) verifies the local
kernel, independence, projection invariance and returned triple.
[The checker](../../scripts/check_triple_boundary.py) constructs
the regular completion and one or two rounds of triangles for all
689 binary matrices with zero through three rows and columns. It
checks the projected greedy answer for four seeded orders each.
The graph and complexity arguments are written proofs.

[Live cycles](../exchanges/LIVE_CYCLES.md) give a complementary positive
result when the order separates the cycles of the improving graph.
