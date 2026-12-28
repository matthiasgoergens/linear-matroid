# Eliminating a block of rows and passing its spare candidates on

We can alternate the two forest algorithms inside a **single** matroid.
A block can have arbitrary size and unbounded treewidth. It interacts
with the remaining problem through a set of boundary rows. Even when
the comparisons used as certificates cross this boundary repeatedly,
only two candidates need pass through a two-row boundary, and at
most one needs both rows.

Minimise in a strict order. Let B be a basis of rows. For every
column x we know a set Dₓ of cheaper labels and a support Tₓ ⊆ B with

    x ∈ cl(Dₓ ∪ Tₓ).

The predecessors can be columns or rows. Rows use themselves as
support and the empty predecessor set. All structural search is free.

## The elimination rule

Choose any nonempty U ⊆ B. Put R = B − U. Let X contain the columns
whose supports meet U and let S ⊆ R be the union of their supports
outside U. In particular no outside column uses any row of U in its
support. There is no such restriction on predecessors.

1. Solve on U ∪ X after contracting R. The projected supports are
   Tₓ ∩ U. For projected predecessors take all ancestors by D links
   that are in U ∪ X, even if the path to them leaves the block.
2. The resulting |U| winners W are **global winners**. Contract
   them. R is now a basis. All remaining labels y of U ∪ X are
   columns, each with a valid new support S. The cheaper certificates
   for these assertions are specified below.
3. Compress these spare labels to a list of at most |S|, deleting
   only certified losers. If S has two rows, at most one survivor
   needs both. Continue with R and the surviving columns.

The second step, including the new certificates, needs no further
comparisons. In particular it does not sort the block or require a
record of when its winners entered the basis.

## Why projection works

In the projection, an external column is spanned by its earlier
ancestors in the block. Follow its dependencies in increasing price
order, since all its support rows have been contracted. This also
proves the validity of the projected supports in step 1. For a
projected winner, the projected test already spans every earlier
external label in the sense that the earlier local labels together
with R span them in M. The global test therefore accepts it by
diminishing returns. Finally W ∪ R is a basis by construction.

## Why the spare labels only need S

For a spare y compute the fundamental circuit of y at W in the
projection. Write J for its members other than y. All are cheaper
than y by optimality. This gives certified comparisons even if the
solver never compared those pairs directly. Take H to be J together
with Dᵧ and all their ancestors, using the original predecessor graph.
These are known cheaper than y.

Set A = U ∪ S and C = R. We have

    y ∈ cl(H ∪ A),      y ∈ cl(H ∪ C).

The first follows from y's old support, the second from J. We claim

    r(H ∪ A) + r(H ∪ C) = r(H ∪ S) + r(B).                    (1)

Initially r(A) + r(C) = r(S) + r(B) by independence. Insert H in
cheap order for the proof only. Every label is spanned over at least
one of A and C given the preceding insertions, since its predecessors
are present and its support is wholly on one side. The increase on
the other side is at most that over S. This gives ≤ in (1). The
reverse is submodularity. Applying submodularity with y added on
both sides now proves y ∈ cl(H ∪ S).

This argument works separately for each y. One may even omit from
S any row unused by y and by all local columns in H, since the
proof only needs to classify the supports encountered in that scan.

Contract W, dropping its members from all certificates. For each
spare use H − W as new predecessors. All outside columns retain
their old supports. Whenever a loser is deleted later, substitute
its cheaper spanning certificate in every predecessor set using it.
Transitivity of closure and of price order makes this safe.

## Compression

Maintain a sorted list. Insert the next spare in price order and
scan the list cheapest first. At each label x collect its predecessors,
all earlier names in the scan and their predecessors into P. If P
spans x, discard x with certificate P. Otherwise shrink S to an
inclusion-minimal support over P and record P as predecessors.
Use the updated certificates throughout. Discarded names can be
omitted from the rest of the scan once their explanations are present.

Each survivor consumes one unit of the marginal rank of S over
the growing P, by the [support sweep](../exchanges/SUPPORT_SWEEP.md).
Thus there are at most |S| survivors. The jth survivor needs at most
|S|−j+1 rows, since a minimal support is independent modulo the
current P. Binary insertion costs O(log(2+|S|)) comparisons for
each new spare, and the scans use no comparisons.

## A linear comparison criterion

For a fixed constant c, eliminate all rows in blocks with |S| ≤ c
and use one of the following local solvers at each step.

* If every projected support has size at most two use
  [predecessor forests](PREDECESSOR_FOREST.md).
* If every local row occurs in at most two nonsingleton projected
  supports use [transposed forests](TRANSPOSE_FOREST.md).
* Any other solver costing expected linear comparisons on the local
  input also works. For example one may sort bounded-size blocks.

Each original column is processed once before it is deleted,
contracted or passed on. Each handoff adds at most c more names to
future calls, including any old rows now used as columns. Each row
is processed as a row once, and there are at most |B| blocks.
Empty-support columns may be discarded at any time. Thus the
total local input size is at most n+c|B|. The comparison bound is
expected O_c(n) for each strict order. At adaptive steps this uses
fresh randomness for the local solvers.

The local conditions can be checked before solving. For a sufficient
test independent of outcomes, propagate c or fewer formal supports
per block, using S itself as an upper bound. For two boundary rows
count at most one nonsingleton and allow either singleton for the
other. This test can use exponential unweighted search. An adaptive
run can instead check the actual conditions and fall back to a general
solver if they fail. Only a schedule meeting the conditions throughout
gets this linear bound.

## Triples on an arbitrary cubic graph

Give each edge two distinct incidence rows p,q, one at each endpoint,
and two more private rows u,v. Introduce three columns per edge with
supports

    {u,v,p},    {u,v,q},    {u,p,q}.

For each vertex add one column supported by its three incidence
rows. Every column has size three. Every row except each v occurs
three times, and v occurs twice. Neither forest test holds on these
displayed supports. There are no leaves. The incidence graph contains
a subdivision of the original cubic graph, so no bounded treewidth
assumption is implicit.

Eliminate {u,v} for each edge. The three projected supports have
sizes 2,2,1. The boundary is {p,q}, so at most one nonsingleton
returns. At the final block of all incidence rows, each row meets
at most one such pair and one vertex star. Use the transposed solver.
This works on every price order for the corresponding fundamental
supports and also with arbitrary certified predecessors satisfying
the same span conditions. It leaves the unrestricted three-by-three
case of [sparse presentations](../certificates/TREE_EMBEDDING.md) open.

## Checks

[Lean](../../LinearMatroid/SupportElimination.lean) proves the winner
transfer and the intersection step (1) through the rank scan of
[TransposeForest](../../LinearMatroid/TransposeForest.lean). The
compression ledger is in [SupportSweep](../../LinearMatroid/SupportSweep.lean).
The complete composition and running cost are written proofs.

[The implementation](../../scripts/support_elimination.py) takes
a partition in elimination order. [Its checker](../../scripts/check_support_elimination.py)
audits each intermediate certificate, residual basis and committed
decision on binary and Vámos instances, and exercises the cubic
construction on the triangular prism. Large structural costs and
the direct path scans in the prototype are outside the theoretical
comparison bound.

[Private triangles](TRIPLE_BOUNDARY.md) show that one returning triple per block already captures arbitrary sparse binary instances.
