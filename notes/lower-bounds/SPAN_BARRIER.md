# How much rank must a single comparison span have?

[Lattice blocks](LATTICE_ROUNDS.md#a-limit-on-universal-rank-based-skipping) give a nearly quadratic prediction barrier when either answer can cover an unasked comparison.

[Cell spanning](../batches/CELL_SPAN.md) suggests a shortcut to linear
comparisons. Assign an integer submodular rank to directed comparisons
so that a spanning set of true comparisons determines the optimum.
If its rank on the true cells is O(n), one call suffices.

**For exact answers the rank can have to be quadratic, even for
ordinary selection.** There is also a bound after any preliminary
transcript, and a weaker bound if we allow mistakes. These are limits
on the parameter in the spanning theorem. They give no superlinear
comparison lower bound for finding a basis.

## What the decoder receives

Fix a strict partial order P already learned. For a linear extension
π let X(π) contain all its true directed comparisons. Choose a
normalised monotone integer submodular function f on these cells
before seeing which extension is true. A decoder must work given
**any** H ⊆ X(π) with f(H) = f(X(π)). Even restricting H to
inclusion-minimal such sets makes no difference, since we can trim
it using f. The decoder can use P and the unweighted matroid.

In particular this covers a decoder that sees only the closure of
X(π). It need not cover a specific algorithm that leaks information
through its choice among spanning sets or through extra comparisons.

## Charge the graph of possible answers

Make one vertex per basis attainable under P. Join two vertices if
two extensions differing by a single adjacent transposition give
those answers. This is a simple graph. Unlike the [swap graph on
labels](../exchanges/SWAP_COMPONENTS.md), it can have exponentially many vertices.

For a basis B write F(B) for the directed fundamental exchanges
b → y with b inside and y outside B. All of F(B) is in every order
giving B. For **any** induced subgraph with vertex set V,

    ∑_{B in V} f(F(B)) ≥ number of edges induced by V.           (1)

Consequently the worst active rank is at least the largest induced
edge-to-vertex ratio. More locally, bound f(F(B)) by the minimum
active rank over orders giving B.

To prove (1), consider an edge B,C. Swapping adjacent labels can
change only their two greedy decisions since all other predecessor
sets are unchanged. Thus B−C = {b}, C−B = {y}, with e = b → y
in F(B) and its reverse in F(C). The two orders have true sets
U + e and U + reverse(e) for the same U.

Charge B the loss f(F(B)) − f(F(B) − e), and likewise C with
the reverse cell. If B's loss vanishes, diminishing returns gives
f(U + e) = f(U), since F(B) − e ⊆ U. If both charges vanish the
decoder receives the identical spanning set U for two different
answers. Therefore the two charges sum to at least one.

At B distinct neighbours charge distinct cells since e specifies
the new basis. The losses sum to at most f(F(B)). Indeed removing
the cells successively only increases each loss. Sum over B.

With no prior comparisons, **every feasible exchange occurs**.
Put B ∩ C first, then b and y in either order, then the rest.
For the uniform matroid of rank r on n elements every vertex has
degree r(n−r). Thus under a uniformly random order even the mean
active rank is at least r(n−r)/2. Selecting half needs at least
n²/8 for even n. This obstruction is of the right order since
ordinary cardinality on all true cells suffices.

## Approximation and randomised preparations

Let distance between equal-sized sets count missed winners.
Suppose the decoder returns an r-set within k misses on every
spanning certificate. Fix t = 2k+1 ≤ min(r,n−r). For a uniform
matroid with no prior comparisons the mean active rank is at least

    r(n−r) / (2t²).                                            (2)

In fact take B uniform and obtain C by exchanging t uniform members
for t uniform nonmembers, independently. The pair is exchangeable.
Put B ∩ C first, then the two difference sets as consecutive groups,
then the rest. Reverse the order of the groups to obtain the second
order, keeping their interiors fixed. The common true cells U omit
only the rectangle D = (B−C) × (C−B) from the first order, and
the reversed rectangle from the second. The two answers are too
far apart for a common prediction. As above, at least one rectangle
must cause positive loss from its endpoint's F.

Given B, fix any inclusion-minimal spanning subset S of F(B).
It has size at most f(F(B)) by integrality and diminishing returns.
Positive loss requires D to meet S. Each cell of S is hit with
probability t²/(r(n−r)), so a union bound and symmetry prove (2).
The case k = 0 gives the exact bound again.

The same argument permits a random choice of f and decoder before
seeing the order. Suppose on each order, with probability at least
1−δ over this choice, **all** its spanning certificates give
predictions within k. For each fixed witness pair both guarantees
hold with probability at least 1−2δ. Multiply (2) by this factor
to bound the mean over schemes and uniform orders. For a fixed
family of nonadaptive spans given together, use their sum as f,
since a spanning set for the sum spans each summand.

For a constant fraction of allowed misses (2) is weak. This is
important for [prediction and repair](../repair/PREDICT.md), which needs only
a constant fraction. In fact for selection, take a graph meeting
every rectangle of two disjoint sets of ⌈εn⌉ labels. O(n/ε²)
random directed edges suffice by a union bound over at most 3^n
rectangles. Fix any successful graph by free search. Use cardinality
on the sampled cells. From any spanning certificate we know exactly
which sampled directions hold. Two consistent top-r answers differing
by at least ⌈εn⌉ would orient a sampled edge between their difference
sets oppositely. Any consistent extension therefore predicts to
within εn. Finding an analogous low-rank approximate span for general
matroids remains open here.

## Verification

[SpanBarrier.lean](../../LinearMatroid/SpanBarrier.lean) proves the
zero-loss implication, endpoint charge, vertex capacity and (1)
given common-cell witnesses and the permutation reversing directed
incidences. The link from adjacent greedy swaps to witnesses, the
uniform counts and the approximation arguments are written proofs.

[Approximate prediction on binary matroids](../adaptive-tests/SHIFT_HEIGHT.md) can
require Ω(n log n) active value even with n/96 allowed misses.
