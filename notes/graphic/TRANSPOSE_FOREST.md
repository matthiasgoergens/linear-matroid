# Turning predecessor supports around

[Pooling occurrences](POOLED_ROWS.md) allows unbounded individual loads when rows become parallel before grounding.

[Predecessor forests](PREDECESSOR_FOREST.md) allow each column to
name two rows after using any known cheaper labels. Here we allow
each **row to be named by at most two nonsingleton supports**. A column can
name arbitrarily many rows. Two maximum spanning forest calls suffice.
In particular this handles triples of unbounded graph treewidth
when each row occurs at most twice.

For a matrix one could subtract earlier columns and then transpose.
An abstract matroid has no such column operation. Instead we show
that one graph computes all suffix ranks, using a rank query for
each of its fundamental cycles. This works without a representation.

## Input and result

Minimise in a strict order. Use a basis B of rows, calling the
remaining labels columns. For each column x supply Dₓ certified
cheaper than x and a row set Tₓ such that

    x ∈ cl(Dₓ ∪ Tₓ).

The predecessors may be rows or columns, with arbitrary reuse and
arbitrarily long chains. Count each row in at most two Tₓ of size at least two after shrinking.
All unweighted search is free, so given a transcript one may search
for such explanations. Shrink each Tₓ to be inclusion-minimal with
its Dₓ fixed. In particular a row already in Dₓ need not occur.
For each b in Tₓ, exchange gives

    b ∈ cl(Dₓ ∪ {x} ∪ (Tₓ − b)).                              (1)

The exact optimum takes expected O(n) further comparisons by the
[graphic solver](LABEL_FILTER.md). Besides the two forest calls the reduction
uses only minima of disjoint groups.

## Singletons are free

Ignore empty supports. For each b group b itself with every column
whose minimal support is {b}. Give b the price of the cheapest label
in that group, keeping its identity for decoding. Run the algorithm
on the original rows with these prices and the remaining columns,
restricting the matroid accordingly. Replace each selected row by
its price donor.

Indeed every original prefix has the same closure as the simulated
prefix at the same price. Induct through the events. Empty supports
are spanned by earlier labels. A singleton x and its row b span each
other given Dₓ by (1), so the first event in a group acts exactly
like inserting b and later events change nothing. All other columns
enter unchanged. Thus even the winner identities decode correctly.

In the proof below, a remaining column x can use the whole simulated
prefix before x in place of Dₓ. It spans the original Dₓ, so the
support property and (1) persist. Minimality need not persist, but
the two implications suffice. From here on all prices and labels
refer to the simulated instance.

## The algorithm

Make a vertex for every column and a root *. Column x labels an
edge x to *. A row labels an edge between its two occurrences,
using * for a missing end and omitting rows with no occurrence.
Keep parallel edges distinct.

1. Find a maximum spanning forest F. Keep all its edges unchanged.
2. For each other edge e find its path in F. If this path visits *
   discard e. Otherwise the fundamental cycle has row labels C and
   column vertices V. Test

       r((B − C) ∪ V) = |B|.                                  (2)

   If true, replace e by an edge from either of its endpoints to *,
   keeping its label. Otherwise discard e.
3. Find a maximum spanning forest of this modified graph. Return
   the complement of its labels in the entire ground set.

Two parallel row edges already illustrate the need for (2). With
the rows dearer than both columns, the two columns can be parallel
to each other or form a basis, even though both need both rows.
The same first forest handles both cases. The rank test distinguishes
them.

## A local rank identity without any frequency restriction

Fix a price cutoff. Let P be the cheap columns, D the dear columns,
and H the dear rows. Write K for the dual of the restriction of M
to B ∪ P. For U ⊆ B,

    r_K(U) = |U| + r_M((B − U) ∪ P) − |B|.

This is also the marginal dual rank after contracting D. In fact D
is dual independent since B is a basis. Two properties hold for
**arbitrary** support sizes and frequencies when testing subsets of H.

* In this formula P can be replaced by just the columns of P whose
  Tₓ meets U. With B − U present, every omitted column is spanned
  by induction in cheap order. All the cheaper rows it needs
  are present since U consists only of dear rows.
* If U and W are disjoint subsets of H and no cheap column hits
  both, their K-ranks add. To see this scan P, starting with three
  backgrounds B − U, B − W and B − (U ∪ W). At each step the new
  column misses one block, hence costs zero on that block's test.
  Its cost on the other test is at most its cost on the joint test
  by diminishing returns. Summing gives one inequality because the
  backgrounds are independent. Submodularity in K gives the other.

The condition on cheap row predecessors is essential. Neither
property assumes that known earlier columns have been assigned to
the same component.

## Proof at a cutoff

Look at the original graph on the dear labels H ∪ D. Its maximum
forest can be taken to be the dear part of F by greedy. Collapse
the D edges to the root for rank calculations. A component away
from the root has only cheap vertices. Edges in different components
are additive in K by the second property above, including the group
of edges at the root. A dropped row with no incidence has K-rank
zero by the first property.

Consider one component with v cheap vertices. Its row rank in K
is at most v by the first property. Every forest of its row edges
after the collapse is K-independent. Indeed for any nonempty forest
U, take a nonroot leaf x. Its only incident row in U is b. All of
Dₓ is present in (B − U) ∪ P, and so are x and the remaining
members of Tₓ. By (1) we can restore b at no M-rank cost. Hence
r_K(U) = 1 + r_K(U − b). Induct.

The root component therefore has rank v. A nonroot component has
rank v−1 or v, including the case of a single isolated vertex.
It has the extra unit exactly when some nontree edge raises rank
over its tree. For an edge with cycle C, peel off all branches of
the tree outside the cycle using the same leaf argument. The
extra unit occurs precisely when C is K-independent. The first
property says that this is exactly (2), since all endpoints of C
are cheap and no other column names any row in C.

Every dear nontree edge has a path of still dearer tree edges.
Thus the algorithm's cycle tests apply in every nonroot component
at this cutoff. In the modified graph the tree edges still connect
the component. It becomes attached to the root exactly when it
has the extra unit. Redirecting edges already within the root
component cannot affect the count. The resulting graphic rank on
dear labels is consequently

    |D| + r_K(H) = r_{M*}(D ∪ H).

This holds at every cutoff. Consecutive differences identify the
dual greedy labels, proving the algorithm.

## A separation at the given basis

Over the binary field take rows b₁,…,bᵣ and columns xᵢ equal to
the sum of rows 1 through i. Supply just the comparisons that put
the columns in increasing index order. Each xᵢ uses its immediate
predecessor and row i, so every row occurs once. If all columns
precede all rows, the original fundamental improving graph has
row 1 incident to every column. Ordinary transposition of this
graph does not meet the two-endpoint bound.

For larger residual supports, partition rows into triples and take
successive prefix sums of the triple sums. Even with all earlier
columns available, the three new coordinates force three rows.
Again row frequency is one. More generally take a cubic graph,
give each edge a row, and take the vertex stars as binary columns.
Prefix-sum these columns along any certified chain. Subtracting
the previous column restores the star supports, with row frequency
two. The rank proof works equally for nonbinary and abstract inputs.

## Scope and checks

The algorithm needs B independent and an explanation for every
column. The [sweep with exceptions](../exchanges/SUPPORT_SWEEP.md)
has different hypotheses. A missing explanation could connect
different components in the cutoff proof. The case of three rows
per column and three occurrences per row remains open here. Even
its [binary special case](../certificates/TREE_EMBEDDING.md)
captures arbitrary linear-size XOR circuits via minors.

[Lean](../../LinearMatroid/TransposeForest.lean) proves the local
rank identity, the scan inequality for separate blocks and the
leaf exchange step. The graph argument is a written proof.
[The implementation](../../scripts/transpose_forest.py) takes
minimal supports as input. [The checker](../../scripts/check_transpose_forest.py)
constructs them from predecessors and compares every suffix rank
and the answer with greedy on binary and Vámos examples. The
prototype scans paths directly, so it does not realise the shared
comparison cost of the theoretical forest subroutine.

[Block elimination](SUPPORT_ELIMINATION.md) allows alternating the two forest solvers with certified boundary supports.
