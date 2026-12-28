# Reducing optimisation to highly connected minors

[Changing resolution](../trees/RESOLUTION.md) charges interactions by rank
loss at each scale. It gives expected linear comparisons under a
summability condition on arbitrary matroid partitions, or on job
window lengths, and a related bound for matrix approximations.

The class of all matroids is minor-closed. Even a *proper* minor-closed
class can contain all binary matroids (take the binary class itself,
or all representable matroids). So closure alone does not get us away
from the main question. It does, however, let us isolate exactly which
instances we need to solve. The arguments here are research derivations
in the comparison model, with no claim of priority.

## The reduction

**Theorem.** Let C be a minor-closed class and fix an integer k ≥ 2.
Linear comparisons on the k-connected members of C suffice for linear
comparisons on all of C. This holds both for deterministic worst-case
and Las Vegas worst-input expected bounds. Constants may depend on k
and the class. No closure under duality is required.

Use ordinary Tutte connectivity. Write λ(A) = r(A) + r(B) − r(E)
where B = E − A. A failure of k-connectivity gives a partition with

    λ(A) < k−1,       λ(A) < min(|A|, |B|).

Handle bounded-size exceptions directly. These separations can be found
without comparing weights. The key is to spend a constant number of
*missing basis elements* per large split, rather than compare a linear
number of elements whenever two children are merged.

### A pass certifying members of the minimum basis

Set L = 4k. The pass returns a subset of the true minimum basis, with
some elements possibly missing. Use an induced consistent strict order.

1. If small (say fewer than 2L elements), solve exactly by sorting.
   If k-connected use the assumed exact solver.
2. Otherwise take a separation as above. If a side A has size below L,
   then
   `r(A) + r*(A) = |A| + λ(A) < 2|A|`.
   Thus A contains a circuit or a cocircuit. Find one for free.
   Delete the heaviest element of a circuit, or contract the lightest
   element of a cocircuit and include it in the answer. Recurse on the
   remaining minor. The circuit and cocircuit rules are exact. This costs
   fewer than L comparisons, removes one element and incurs zero loss.
3. If both sides have size at least L, recurse **separately** on M/B
   (ground A) and M/A (ground B). Return the union of the certificates.
   These are two independent calls. We are not contracting both sides
   in the same instance.

**Why step 3 is safe.** For x in A, the greedy test in M/B asks if x
raises the rank after all of B and the cheaper elements of A. This set
contains the globally cheaper elements, so a positive answer implies
global membership by diminishing returns. The argument for B is identical.
The converse need not hold. But the two child ranks sum to

    (r(E) − r(B)) + (r(E) − r(A)) = r(E) − λ(A).

The child certificates lie on disjoint grounds. Hence the number missed
is exactly the sum of the child misses plus λ(A). No exchange computation
is needed at the merge. This is the dual of safe rejection on restrictions.

**How much can be lost?** If a pass on n elements has s binary splits,
then Ls + min(L,n) ≤ n. Induct on the call tree. A unary removal preserves
the inequality, and at a binary split each child contributes a full L
in its minimum term. This works even if unary removals later shrink those
children below L. Total misses are at most ks ≤ n/4. The terminal grounds
are disjoint and each peeled element is processed once. Thus the pass
costs O(n) comparisons, independently of the depth of the split tree.

### The other pass and exact recovery

Run the same pass on the dual with reversed weights. Its optimum is the
complement of the original minimum basis. Any terminal k-connected dual
minor can be solved by complementing a solution on its primal minor in
the original class, since duality preserves λ and interchanges deletion
and contraction. This is why the class itself need not be dual-closed.

Contract the first pass's certified members and delete the second pass's
certified nonmembers. Together they leave at most n/2 undecided. Recurse
exactly on that minor and adjoin the contracted elements. The geometric
sum proves the theorem. The progress guarantee is pointwise even if the
terminal solvers use randomness. Fresh randomness and uniform expected
bounds suffice for the comparison analysis.

**Consequence for lower bounds.** For every fixed k, a class with
unbounded comparison cost per element must already have unbounded cost
per element on its k-connected members. Choosing k successively larger
gives a sequence with both connectivity and cost per element tending to
infinity. This applies to a proposed counterexample class closed under
minors. Separations alone cannot be its source of hardness.

## Unconditional applications

[Binary packing](BINARY_SPACERS.md) extends the regular case below to
excluding fixed direct sums of Fano planes and of dual Fano planes.

* **Regular matroids.** [Seymour's decomposition theorem](https://doi.org/10.1016/0095-8956(80)90075-1)
  splits regular matroids by 1-, 2- and 3-sums into graphic, cographic
  and ten-element exceptional pieces. In particular a large 4-connected
  regular matroid is graphic or cographic. Take k = 4, using the
  [deterministic MST comparison result](https://arxiv.org/abs/2611.31187)
  and its dual. Thus **all regular matroids have deterministic linear
  comparison complexity**. The reduction needs only the highly connected
  case of Seymour's theorem, with no implementation of sum interfaces.
* **Bounded branch-width**, without a representability assumption.
  Suppose every cut displayed by a subcubic branch tree has λ ≤ w.
  Such a tree on n leaves has an edge with both sides at least n/3
  for n ≥ 3 (use a centroid). For n > 3w this rules out (w+2)-connectivity.
  Branch-width does not increase under minors, by pruning the tree and
  monotonicity of connectivity under minor operations. Thus the terminal
  cases have bounded size. The result is deterministic. Here w bounds λ
  itself, avoiding the conventional offset of one in some definitions.
  See [Geelen, Gerards and Whittle](https://math.uwaterloo.ca/~jfgeelen/Publications/bw_wqo.pdf).
* **Frame matrices over any field**, meaning at most two nonzeros per column,
  admit expected linear comparisons. Here is a direct argument using
  [the one-sided lemma](../heaps/UPPER.md). The class is minor-closed. Contracting
  a nonloop uses a pivot row to clear its column and then removes that
  row and column. Each other column losing the pivot row gains at most
  the one other row of the pivot column. When R ≥ n/8, keep contracting
  certified members until ⌈n/16⌉ have been found. Before each step the
  remaining rank is at least n/16. There are at least that many nonzero
  rows, sharing at most 2n nonzeros. Some nonempty row therefore has
  support at most 32. Its support contains a cocircuit, since deleting
  the support reduces rank. Find a cocircuit inside it for free and
  contract its lightest element. This gives a linear pass for minimum
  bases. Reverse weights for maximum bases as needed in the lemma.
  Dual frame matroids follow by complementation.

## Stability under bounded rank perturbations

Suppose P and Q are on the same ground and Q is a quotient of P. We
use the property that whenever x raises rank over a set in Q it also
raises rank there in P. Thus opt(Q) ⊆ opt(P) in a common order. Put
d = r(P) − r(Q). Given either optimum, the other can be found in
O(dn) comparisons:

* To go up, contract the known optimum of Q in P. Find d further
  elements greedily, scanning for the cheapest feasible one each time.
* To go down, restrict Q to the known optimum of P. Solve by duality,
  since the restriction has corank d and contains the optimum of Q.

In fact the [rank-sensitive bound](../../THEORY.md) also applies to these
residual problems if d grows slowly. For a representable example let
two matrices on the same columns differ by rank at most t. Stack them.
Its matroid P projects onto both original matroids, and its rank is
at most t larger than either original rank (the extra rows are spanned
modulo the old ones by rows of the difference). Solve the easy instance,
go up to P, then down to the target. This costs O(tn) extra comparisons.
A representation or quotient witness may be supplied or precomputed
independently of weights. This is a comparison theorem. It does not
bound the computational cost of recognising the class.

Thus the main reduction still works if each highly connected member is
a bounded-rank perturbation of an easy represented matroid, with uniform
constants. For example a fixed bound on the perturbation of graphic
or cographic pieces yields deterministic linear comparisons.

## Proper minor-closed classes over a prime field — conditional

See [the research problem](HYPOTHESIS.md) for the quantifiers and a
sufficient counterexample criterion in the binary case.

[Grace and van Zwam, Hypothesis 4.2](https://arxiv.org/pdf/1712.07702#page=21)
propose that for a proper minor-closed class over a fixed finite field,
sufficiently Tutte-connected members are bounded-rank perturbations of
frame matroids, dual frame matroids or matroids confined to a proper
subfield. The same paper gives counterexamples to an earlier *vertical*
connectivity formulation. We use the ordinary connectivity hypothesis
only as a conditional statement. We have not verified a proof of it.

For a prime field there is no proper subfield. Thus this hypothesis would
give expected linear comparisons for every proper minor-closed class
within the representable matroids over that prime field. Over GF(2)
a frame matrix represents a graphic matroid (add a common root for
singleton columns, and treat zero columns as loops). Hence **the binary
conclusion would even be deterministic**. For nonprime fields a class
may contain the entire subfield class, so an induction restricted to
proper classes would leave a gap.

An unconditional goal suggested by this argument is weaker than a full
structure theorem: show that sufficiently connected members of a given
class have a cheap one-sided certificate in the high-rank regime, with
enough control of the minors needed by the sampling algorithm. Solving
only those members by an algorithm that recursively assumes the result
for arbitrary minors without a cost bound would be circular.

## Verification

[Separation.lean](../../LinearMatroid/Separation.lean) checks the split-rank
arithmetic, the small-side alternative, the loss bound on arbitrary
unary/binary pass trees, the half-size residual and the greedy implication
under a quotient hypothesis. The construction of these trees from actual
minor operations, the structural applications and comparison costs are
written arguments. No structural hypothesis is a Lean axiom.

Run `python3 scripts/check_separation.py` (Python 3.10+) for an independent
exhaustive check of the two child certificates, the loss on both sides,
and the small-side alternative on all 32,768 labelled binary 3 by 5
matrices and all 15 nontrivial unordered splits of each.
