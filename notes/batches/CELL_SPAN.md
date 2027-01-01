# Spanning true comparisons by alternating half samples

[Pair thresholds](../lower-bounds/PAIR_PILOTS.md) take expected O(n log log(4+n)) comparisons for arbitrary graphs, giving the same bound for two-comparison certificate detection.

[A rank lower bound](../lower-bounds/SPAN_BARRIER.md) limits using one fixed span
to recover an optimal basis, even for ordinary selection.

There are n labels in strict order. A cell (x,y) is active if x is
cheaper than y. Take any known normalised, monotone, integer-valued
submodular function f on cells. Write X for all active cells, r = f(X).
Find H ⊆ X with f(H) = r.

**Theorem.** Expected O(n log₂(2+r/n)) comparisons suffice on each
order, without knowing r. This sharpens [active span](ACTIVE_SPAN.md)
and replaces its three simultaneous accounts by one coin flip identity.
For matroid rank we can trim H to a basis by free structural tests.
Cells we wish to ignore can simply have zero marginal. For coverage
functions the theorem identifies every group containing a true cell,
even if its cells are spread across unrelated rows and columns.

This is sharp already for modular f. Count directed cells inside
disjoint cliques of size b ≥ 2. The output must include all true
within-clique comparisons, sorting each clique with r = n(b−1)/2.
A uniform order within each clique gives the Ω(n log b) average
lower bound, hence also a worst-order expected lower bound.

## One recursive call

In the current rectangle, toss a fair coin for each row. Recursively
span the active cells of the sampled rows S. At the next level
sample columns instead, and keep alternating. Empty sides stop.
Write P for the child's returned certificate. For each omitted row i
give the [submodular spanning algorithm](SPAN_BATCH.md) the function

    f_i(Y) = f(P ∪ ({i} × Y)) − f(P)

on the current column set. Run **one batch** with the same frozen P
for every row. Return P and the union of all reported cells. On
column levels exchange axes and reverse the order.

A set and a spanning subset are interchangeable in every extension
by diminishing returns. Thus P has the same effect as all active
sampled cells. Each omitted row is spanned after adding its own
report to P and remains spanned after adding all other reports.
This proves correctness. Only the child certificate and unweighted
function evaluations are needed to specify the batch.

## The entire batch costs one rank budget

Condition on the rectangle before its coins. Let g(S) be the value
of all active cells of rows S. This is monotone submodular on rows.
The batch parameter of the spanning algorithm is exactly

    K = Σ_{i outside S} (g(S+i) − g(S)).

Flipping the coin of i gives

    E K = E Σ_{i in S} (g(S) − g(S−i)) ≤ E g(S) ≤ r.

Indeed successive removals only increase the cost of removing each
row. Overlaps and jumps larger than one are harmless. This applies
even when the child chooses its certificate randomly.

Let m denote the sum of both side sizes. At depths 2j and 2j+1 its
expectation is at most 2n/2^j by alternating the thinnings. Treat
terminated calls as empty. By joint concavity and monotonicity of
F(m,k) = m log₂(2+k/m), with F(0,k)=0, the expected total cost is

    O(Σ_{j≥0} F(2n/2^j,r)) = O(F(n,r)).

A whole sample equal to its parent can be treated as a dummy level.
The depth is finite almost surely by the same geometric estimate.

## Consequences for arbitrary matroids

* With the [vector construction](ACTIVE_SPAN.md#application-to-any-reference-basis)
  of dimension dn, preserve all improving-graph components after
  **any** fewer than d vertex failures in expected O(n log₂(2+d))
  comparisons. This gives one certificate for all partitions and
  all crossing matching numbers capped at d.
* [Exchange boundaries](../exchanges/EXCHANGE_BOUNDARY.md) need only the names of
  external neighbours of specified blocks. Give each comparison all
  the block-neighbour pairs it witnesses as coverage groups. If the
  total number of such pairs realised is q, learn them all in expected
  O(n log₂(2+q/n)) comparisons. Even dense block interiors are free
  of this charge.

## Scope

[CellSpan.lean](../../LinearMatroid/CellSpan.lean) proves the fair-mask
identity, deletion bound and assembly of simultaneous reports at
one frozen certificate. The comparison subroutine and expected cost
composition are written proofs. Run `python3 -B scripts/check_cell_span.py`
for binary rank and coverage checks, including all masks on both
axes. Direct scans stand in for efficient comparison batches.

[Arbitrary closure operators](CLOSURE_SPAN.md) need only a bound on
the length of sequences of nonredundant true comparisons.
