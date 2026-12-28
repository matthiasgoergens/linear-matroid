# Sparse changes separate optimisation from projection reports

[Improved perturbation threshold](../repair/REPAIR_FRONTIER.md#a-balanced-binary-example)
replaces the logarithm and double logarithm by a double and triple logarithm.

For every fixed 0 < ε < 1 there are binary matroids on two supplied
bases with both of the following properties.

1. **Every order** admits the same Las Vegas optimisation algorithm
   with expected O(n) comparisons.
2. On **uniform random orders**, covering Ω(n) labels in expectation
   by [grouped laminar projections](../lower-bounds/MENU_BARRIER.md) costs Ω(n log n)
   expected comparisons. This allows n^(1−ε) bits to select the plan
   and up to 2^(n^(1−ε)) projections per union.

Thus the distinction survives even if we compare unrestricted
optimisation on its worst input with projection reports on average.
The upper bound uses a single weight partition and rank-sensitive
sampling. The construction also gives a positive result about
perturbing **arbitrary** binary representations.

## A rank estimate uniform over all weight orders

Start with any binary matrix [I | A] of rank r on n labels. Flip
each entry of A independently with probability p ≤ 1/2. Even allow
a final correction chosen after seeing the flips from a prescribed
list of at most 2ⁿ additive binary matrices. For an integer s ≥ 1,

    Pr[for some correction, some r-set loses ≥ s ranks]
       ≤ 2^(3n) exp(−p s²).                                      (1)

Indeed an r-set with j outside columns has rank r−j plus the rank
of their j by j submatrix on the omitted identity rows. Fix the set
and correction, and suppose j ≥ s. If that submatrix has rank at
most j−s, some j−s of its columns span all the others. Fix those
indices and expose their entries. In the span there are at most
j−s coordinate positions whose values determine a vector uniquely,
by choosing independent rows of a basis matrix. Pad to j−s positions.
Expose these positions of the remaining s columns. For the desired
event, **all s² remaining bits are now forced**, or success is
impossible. Each has conditional probability at most 1−p of taking
the prescribed value. Union bound over column choices, r-sets and
corrections proves (1). No independence between these events is used.

In particular with s = ceil(2√(n/p)) the failure probability is
exponentially small. For p at least (log n log log n)²/n and at
most 1/2, we have s = O(n/(log n log log n)). The [global pivot
bound](../heaps/UPPER.md#1-a-single-global-weight-pivot) gives expected O(n)
comparisons on **every** order of the resulting matroid, simultaneously
for every allowed correction, with probability 1−exp(−Ω(n)).
Select the cheapest r labels. If they lose u ranks, the restriction
has corank u and the remaining contraction has rank u. Solve both
by [sampling and duality](../../THEORY.md#verification-and-sampling).
The expectation here is over solver coins for a fixed realisation
of the matrix and fixed weights. The high probability statement
concerns the initial choice of matrix.

The perturbation changes the matroid. This proves no bound for
recovering the original answer from the perturbed one.

## Keeping the projection lower bound

Use the construction in [the advice bound](../lower-bounds/MENU_BARRIER.md) with
a = g = floor(n^(1−ε)), h = a + g + ceil(log₂ n), m = n/2 and
d of order (n/h)^(1/4). Before diagonal completion, independently
flip entries of its bipartite incidence matrix at rate p = d/(64m).
This rate is polynomially larger than the threshold above for all
sufficiently large n. Include all 2^m diagonal corrections in (1).

With probability tending to one, at most d/8 entries change in
every row and column. Indeed the probability of at least u = ceil(d/8)
flips in a given line is at most

    binom(m,u) p^u ≤ (e/8)^u,

and d grows as a positive power of n. Hence there exists a
realisation satisfying both the rank and the edit bounds. Now
[complete the diagonal](../../LinearMatroid/BinaryDiagonal.lean) to make
the two halves bases.

For either side, a set of v ≤ floor(n/(131072d)) vertices initially
had at least dv/2 private neighbours. At most (d/8 + 1)v of these
can be lost, since each lost neighbour requires an edited incidence
from that set. This leaves at least dv/3 for large d. Maximum degree
is at most 2d. Thus the entire advice proof applies with block rank
threshold 2d in place of d+1. The exceptional region has size at
most (2d+1)ceil(n/d²) = o(n), and the number of candidate flats per
block is at most (n+1)^(2d). Neither affects the asymptotic bound.
This proves the simultaneous separation.

## Verification

[PinnedBits.lean](../../LinearMatroid/PinnedBits.lean) proves the product
mass estimate when the free coordinates uniquely determine the
remaining bits. The weights are natural numbers, so division by
total mass gives the rational probability bound used in the
construction. [BinaryDiagonal.lean](../../LinearMatroid/BinaryDiagonal.lean)
proves the correction step. The submatrix argument, simultaneous
existence and application of the two comparison bounds are written
proofs. The construction is existential and all structural
computation is free.
