# Allow dense interaction at a merge

[Interaction versus comparison rate](../repair/INTERACTION_RATE.md) also applies to these surrogates. An inverse power greater than one of log-star suffices in the tree criterion.

[Local free product errors](FREE_MERGE.md) add across ordered splits.
Sublinear power bounds on balanced splits give expected linear
comparisons, including for typical random triangular binary matrices
on every weight order.

[One bit across each cut](SPLIT_WIDTH.md) charges the smaller of
the connectivity before and after a prefix, maximised over prefixes.
The charges add on a tree and give expected linear comparisons for
bounded width even when ordinary connectivity is unbounded.

The [multiscale cut theorem](../repair/SCALE_REPAIR.md) charges even a uniform
matroid for a large cut. Instead we can allow a common quota for
free and charge only the remaining rank defect. The quota can be
in **either direction independently at each node**. This combines
the [two-heap algorithm](../heaps/TWO_HEAPS.md) with multiscale repair.

## One merge

At a node with matroid M choose a partition into nonempty parts
and first work in the primal. Write k = r(E). For a set X put

    u(X) = ∑_i r(X ∩ E_i),
    d = max_X [min(k,u(X)) − r(X)].

Everything defining d is unweighted. Equivalently d is the largest
nullity of a k-set independent inside every part. Indeed take a
maximum locally independent subset of X and trim to k if needed.
If short of k, extend it within the parts. Nullity cannot decrease
by extension. The reverse inequality follows by taking such a k-set
for X.

Compute each restriction's cheapest basis. Of their union keep
the k cheapest labels. The worst possible number of missed winners
is **exactly d**.

Every global winner is a local winner by diminishing returns. At
the first prefix containing k local winners, greedy in the parts
gives u(X)=k. Thus the selected k labels already contain all r(X)
global winners in that prefix. Conversely, putting a witnessing
k-set first selects it and misses exactly its nullity.

Errors propagate additively. Replacing each local answer by an
equal-sized prediction with e_i misses gives at most d + ∑ e_i
misses. A single replacement of one candidate by another changes
the cheapest k by at most one exchange. Apply this one replacement
at a time. This argument requires neither independence of the
predictions nor knowledge of the error counts.

For a dual merge use the same definition and calculation in the
dual with reversed order. As children in the original polarity take
M/(E − E_i) on E_i, whose dual is the required restriction of M*.
Complementing equal-sized answers preserves the number of misses.

## A tree supplies a nearby matroid on all orders

Choose any tree of the above merges. The child matroids are the
actual restrictions or contractions just specified. At any frontier
keep its actual matroids and replace all earlier primal merges by
direct sum followed by truncation to k. For a dual node take the
dual operation. Call the resulting matroid N. The ranks at every
retained node agree with their original ranks, since the sum of
child ranks in the chosen orientation is at least the target.
Induction and the one-merge bound give

    |greedy(M) △ greedy(N)| ≤ 2 ∑_{replaced v} d_v

for every order. Computing N uses only leaf solves followed by the
two-heap algorithm. There is no depth multiplier.

The same absolute error bound holds **for every corresponding
minor**. To compare answers after contracting C and deleting D,
extend the given order by putting C first and D last, in any fixed
internal orders. The two answers on the remaining labels are
restrictions of the respective full greedy bases. Ranks of the
two minors may differ, so keep the Hamming bound.

All minors of N can be solved by pushing each removal through the
quota gates, as in [the two-heap proof](../heaps/TWO_HEAPS.md). A frontier
block of size at most b now costs at most ceil(log₂ b) comparisons
per remaining label by sorting. The upper expression costs at most
66 per label. Frontier blocks in a class with linear solvers on
all their minors may be arbitrarily large, with uniform constants.
For example one may mix graphic and laminar blocks.

## Exact optimisation from a sequence of approximate trees

**Theorem.** Suppose for each 2 ≤ b ≤ n one can choose such a
tree with frontier blocks of size at most b or with the stated
minor solvers. Suppose

    ∑_{replaced v} d_v ≤ C n / (log₂ b)^a

for fixed C and a > 1. Then deterministic leaf solvers or Las Vegas
leaf solvers both give exact optimisation in expected O(n) comparisons
on every weight order. The partitions, polarities and even tree
shapes need not agree between scales.

Use b_j = 2^(D^j) with D^(a−1)>4 as in the
[general comparison account](../repair/SCALE_REPAIR.md#general-comparison-account).
At level j predict with the corresponding minor of the scale-j
surrogate. This costs O(m D^j) on m live labels with at most
2Cn/D^(aj) bit errors. Square repair gives the conclusion. Without
any large solver leaves the best tree can be found by finite search
from the rank table. A solver leaf requires an available presentation
or a way to recognise and solve it.

In particular consider one balanced tree with each child at most
ρ times the size of its parent for a fixed ρ < 1. A bound d_v ≤
c |E_v|^α with α < 1 suffices. Stop at b and charge each larger
node equally to its labels, giving total defect at most
c n b^(α−1)/(1−ρ^(1−α)) as in the earlier cut theorem. A binary
primal split has d ≤ λ by submodularity, but the improvement can
be arbitrarily large. At a balanced split of a uniform matroid of
rank n/2 the connectivity is n/2 and the defect is zero. If all
defects vanish the tree is exact and no repair is needed.

More generally the proof only needs surrogates N_b with a uniform
Hamming bound over orders and the stated comparison costs on their
minors. The error can be computed without weights by maximising
the total variation of r_M−r_N along full subset chains, since
successive differences are exactly the membership bit differences.
This does not show that every matroid admits good surrogates.

[Lean](../../LinearMatroid/CappedMerge.lean) checks the miss triangle
inequality, nonexpansion of equal-size candidate replacement after
a cap, and the prefix deficit argument for arbitrary decision
streams. The assembly and asymptotic arguments are written proofs.
