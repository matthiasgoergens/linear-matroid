# Selection after all two-row rejections

[Variation of simplification nullity](CLASS_VARIATION.md) counts
exactly the misses of the two-outsider test and gives a linear
solver when a hidden layout permits one independent crossing.

Let A be any basis of a rank-r matroid M, B its complement, n the
total size. Fix the weight order inside A. All priorities are strict
after public tie breaking. For each prefix P of A, including the
empty one, consider

    N(P) = (M/P) restricted to B.

Remove loops and take one representative of each parallel class.
Suppose the resulting matroid is uniform with rank cap r−|P|,
meaning any set of at most that size is independent. The classes
may change, and there can be arbitrarily many of them.

**Theorem.** Under this condition the following two steps solve
every interleaving and every order of B in expected O(n) comparisons.

1. Reject every label that loses with the help of at most two
   labels of B, counting the loser itself if in B.
2. Select the r cheapest survivors.

Only B labels are counted in step 1. All earlier A labels are
available for free in the spanning test. In fact the condition is
**necessary** for these steps to work on every such interleaving.
The algorithm is given neither the order of A nor the changing
partitions. A single rank test certifies whether it worked on the
actual input, even when the condition fails elsewhere.

This combines [the parallel tree](PARALLEL_TREE.md) with ordinary
selection. Independent parallel classes and a single uniform
matroid are both special cases. For a mixed example take a forest
on r vertices with some additional disjoint bridges, r edges in
all, as A. Add B consisting of the r edges from a new root to the
vertices, then truncate the graphic matroid to rank r. Each forest
contraction can merge classes, and each disjoint bridge uses one
unit of quota without merging any. The simple rank cap applies at
every cut. The theorem only requires the rank condition along one
order and assumes no representation.

## Computing the rejections

Just before x let P and Y be the cheaper members of A and B.

* Reject x in A if x is spanned by P and at most two members of Y.
* Reject x in B if x is spanned by P and at most one member of Y.

One implementation uses [all two-row projections](TABLE_ROUTE.md)
in the reversed dual, with reference basis B. For each J ⊆ B of
size at most two, contract B − J and retain all of A and J. The
union of the free dual winners is exactly the desired rejection set.
Indeed the primal counterpart is restriction to A ∪ J. A losing
label there has exactly the allowed witnesses and every allowed
witness works in one such restriction. The empty projection has
no free dual winners. This argument permits arbitrary matroids.

Here is another implementation that explains what a repeated tree
date means. Keep **all** edges of the parallel tree, including the
initial edges, which come first. Add one star edge per b in B from
b to the root, labelled b. Process the tree dates and star labels
together by [graphic optimisation with repeated keys](../graphic/LABEL_FILTER.md),
breaking ties between copies publicly. Reject a real label when
**any** of its copies is excluded. An A label without copies is retained.

A star loses exactly when its class is grounded, either because it
is a loop or because a cheaper star meets the class. At a date x
of A, collapse the earlier tree edges. The edges of date x form a
forest on these components. Earlier stars identify the root and all
classes meeting Y. Some edge of date x is rejected exactly when
one tree of this forest contains two of the identified vertices.
Indeed such a path becomes a cycle, including the possibility of a
loop. Otherwise the identifications only glue separate trees at a
single vertex.

That event says a previously nonloop member of Y becomes a loop,
or two previously distinct nonloop classes meeting Y coalesce.
Either makes x spanned over P by one or two members of Y. Conversely
a minimal witness of size one becomes a loop, and one of size two
becomes a parallel pair on contracting x. Here we use independence
of A. The equivalence holds even when a date has many copies and
the rejected copy alone would not have been a valid test.

## The exact obstruction and an error bound

Define

    ρ = min( {r} ∪ { |P| + |C| − 1 :
                    C a circuit of N(P), |C| ≥ 3 } ).

Thus ρ = r exactly under the stated condition. For any interleaving
let f be the rank just before the first true loser surviving the
filter, or r if there is none. Then

    min over interleavings and B orders of f = ρ.

For the lower bound consider such a loser x. Choose inclusion-minimal
T ⊆ Y spanning x over P. It is independent over P by minimality.

* If x belongs to B, then T + x is a circuit of N(P) of size at
  least three. The preceding rank is at least |P| + |T| ≥ ρ.
* If x belongs to A, then T is a circuit of N(P + x) of size at
  least three. Indeed contracting x makes T dependent and no proper
  subset spans x over P. The preceding rank is again at least
  |P| + |T| ≥ ρ.

For the reverse bound when ρ < r put an attaining P first, then
its entire C in any order, then finish the lists. The final member
of C is the first loser. No pair in C is dependent over P, so it
survives. This also disproves exactness on this interleaving.

Write H for the r selected labels and G for the true optimum.
On **every input** the following exact error formula holds.

    |H − G| = |G − H| = r − rank(H) ≤ r − f ≤ r − ρ.

Indeed all discarded labels lose. At the cutoff ending H the
retained labels span the entire prefix, and every true winner
through that cutoff belongs to H. If a surviving loser was selected,
the winners preceding the first one are included. Otherwise H is
already exact. This proves the formula and the certification rule.

For L = (1 + log* n) log₂²(2(1 + log* n)), use
[repair](../repair/REPAIR_FRONTIER.md) with [the general solver](../general/FLOOD.md)
to get expected O(n + (r − rank(H)) L log₂(2L)) comparisons.
Thus even circuits of size at least r−|P|+1−k in every simplification
cost at most k misses. No bound on the number of circuits is needed.

## Scope and checks

This does not establish the general linear bound. For instance
put many disjoint triples of a binary rank-two circuit in B, with
A a disjoint copy of two basis labels per triple. Give B all the
early prices, triple by triple. All triples survive the filter and
the selection can miss a linear number of winners. The example
itself splits trivially.

[Lean](../../LinearMatroid/ClassSelection.lean) proves the two rank
bounds for a missed loser given a minimal support and the rank
of a selected prefix under soundness and lateness. The projection
and graphic reductions, construction of a worst interleaving,
and comparison complexity are written proofs.

The [prototype](../../scripts/class_selection.py) implements the repeated-date
algorithm. [Tests](../../scripts/check_class_selection.py) check exact agreement
with the small-witness test, rank error and the first missed rank
on 9,531 cases, including 500 truncated graphic examples. They
also verify the worst-interleaving equality exhaustively for 516
small fixed orders of A. Test oracles use direct scans and sorting,
so the measurements concern correctness only.
