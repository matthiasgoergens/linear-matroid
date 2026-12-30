# When can we afford all projections?

[Sorting both projection unions](SMALL_STABLE.md) finds every stable batch of at most t pivots in deterministic O(n + w log(w+1)) comparisons for actual combined union size w.

[Batch repair](BATCH_REPAIR.md) uses just the union of the answers
to many matroid problems. Its sampling algorithm computes each answer.
This distinction matters even for graphic matroids.

[Row partition refinement](ROW_SPLIT.md) characterises the union
for t = 2, including a reduction back to two disjoint bases.

## A table that sorts

Take a path of r edges as the supplied basis B. Double each of the
first r−1 edges with a parallel outsider xᵢ. Add a shortcut z joining
the endpoints of the whole path. The outsiders form a second basis.
Give z the lowest weight and the xᵢ arbitrary distinct priorities.
Put the original path edges last in a fixed order.

Contract all path edges except i and j, where i < j < r, and restrict
to outsiders. The shortcut wins. After taking it, the only remaining
nonloops xᵢ and xⱼ are parallel. Thus the optimum is

    {z, min(xᵢ,xⱼ)}.

The table for all such pairs sorts r−1 keys, so requires Ω(r log r)
comparisons even in worst-case expectation for a zero-error algorithm.
Indeed a deterministic tree needs distinct leaves for every permutation
and therefore average depth at least log₂((r−1)!) under uniform order.
Average this inequality over the random bits.

The union for these pairs consists of z and all xᵢ except the maximum
(for r ≥ 3). Include pairs with the last path edge and the union is
the entire outside basis. The original optimum is also that basis.
Even two-row projections can therefore spend a sorting budget on
information the repair step never uses. This obstruction applies to
the explicit table, including the intermediate answers of the shared
filter if demanded on this input. It gives no lower bound on computing
the union alone.

## Width as a sequence of rank increases

Fix the contractions and the common outside ground set T. Define w as
the maximum size of the union of greedy answers over all orders and
restrictions of T. Equivalently, w is the longest sequence of distinct
labels x₁,…,xₛ in T such that each xⱼ increases rank over its predecessors
in **some** projection, which can depend on j.

Indeed, take the union in increasing order and drop the other labels.
Each rank increase persists by diminishing returns. Conversely restrict
to the sequence and present it in that order. One can also append all
unused labels without changing these jumps.

For a binary representation [I | A] with the identity as B, projecting
to J simply keeps rows J. Hence for projections with |J| ≤ t the
sequence criterion is precisely the existence of binary vectors vⱼ of
weight at most t with

    vⱼᵀ A[xᵢ] = 0  for i < j,       vⱼᵀ A[xⱼ] = 1,

where A[x] denotes column x. A column outside the earlier span admits
a separating functional by extending a basis of that span. Extend the
functional by zero off J. Conversely take J to be its support. Thus the
union for a given order is the set of first nonzeros of all sparse row
combinations, with duplicate nominations counted once.

## One bound uniform over all orders

Take A to be r by r with independent fair bits. Write
L = ∑_{i=1}^t binom(r,i), for 1 ≤ t ≤ r. For either polarity let wₜ
be its width. The probability that **either** width reaches s is at most

    2 (r L)^s 2^(−s(s+1)/2).

Fix s distinct ordered columns and s candidate functionals. The required
triangular matrix has full rank, so dependent functionals cannot work.
For independent ones the s evaluations on each column are independent
fair bits, independently across columns. We prescribe s(s+1)/2 bits.
Sum over the at most (r L)^s choices. The dual in the swapped basis
uses the transpose of A, so a union bound pays a factor two.

In particular, with probability tending to one, simultaneously for
every t and every weight order, both widths are

    O(log r + t log(er/t)).

For example use s = ceil(4 log₂(2rL)), sum the tails over t and use
L ≤ (er/t)^t. Conditioning on the outsiders also being a basis costs
at most a factor four, since the invertibility probability is
∏_{i=1}^r (1−2^(−i)) ≥ 1/4 by exposing successive columns and bounding
the product after the first term by one minus the remaining sum.

For n = 2r and t of order n / (log n (log log n)²), the width bound
is O(n / (log n log log n)). Substitution into the batch cost gives
expected O(n) comparisons for that many units of simultaneous prefix
repair. The function w(1+log(n/w)) with natural logarithms is increasing
up to n. The matrix is random only to exhibit matroids. Once fixed
with this property, the comparison guarantee holds on *every* input
order. [Median splitting](../heaps/UPPER.md) already works well for random
dense matrices. The point here is to measure the projection method.

## Scope and checks

[ProjectionWidth.lean](../../LinearMatroid/ProjectionWidth.lean) proves
extraction and realisation of the sequence and the triangular criterion
given a separator equivalence. The graphic construction, linear algebra
and probability estimates are written proofs. Run
`python3 -B scripts/check_projection_width.py` to check the sparse description
on all 24,576 ordered restrictions with t = 1,2,3 of all three-by-three
binary matrices and distinguish all 5,040 permutation tables at r = 8.

[Even the union can force sorting](UNION_BARRIER.md) on another
family with growing projection size, already on nested matroids.
