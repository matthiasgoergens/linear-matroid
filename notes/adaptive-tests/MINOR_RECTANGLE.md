# A large minor can retain the whole description and still be easy to optimise

Can the [degree-three reduction](../certificates/TREE_EMBEDDING.md) pay for recursive
calls by keeping an exact sparse representation of size linear in the
number of remaining labels? Here is a limitation, and a comparison
algorithm on the very instances that exhibit it.

Fix any binary n by n matrix A. Independently flip each bit with
probability p = d/n, 1 ≤ d ≤ n/2, giving M. Use [I | M] with 2n
labels. Set H = 1 + log* (2n) and P = H log₂³(2H).

**Comparison theorem.** Except with probability exp(−Ω(n)) over the flips,
simultaneously for **every minor and every weight order**, we can find
the exact minimum basis in expected

    O(n + nP/√d)

weight comparisons. Thus d ≥ P² suffices for linear comparisons in
the original number of labels. The guarantee also holds for any
independent binary entries whose atom probabilities are at most 1−p.
The expectation is only over the algorithm. Structural computation
is free. No assumption on the distribution of weights is needed.

**Description theorem.** Fix 0 < α ≤ 1 and take d growing to infinity
with d ≤ √n. With probability tending to one, **every** minor of rank
and corank at least αn needs Ω_α(nd log₂ n) bits in any one fixed
lossless description scheme. This allows arbitrary changes of basis
and auxiliary variables. In particular it needs Ω_α(nd) size as a
minor of a binary degree-three presentation, or as a fundamental
matrix computed by an XOR circuit, even allowing the dual.

For A = 0, the original matrix has O(nd) ones with high probability,
so the degree-three host has size O(nd). Even after exposing its
middle minor and shrinking that further, the same size can be
necessary. This applies down to any fixed positive retained fractions
of rank and corank. The constant depends on those fractions.

Yet **d ≥ P^(2/3) already suffices to pay O(nd) comparisons** on that
middle problem or any of its minors. At d around P^(2/3) the general
bound O(nH log₂²(2H)) alone is too expensive for this budget. At
d ≥ P² the comparison bound even drops to O(n), despite the large
description. These conclusions concern the embedded minor. Arbitrary
orders on its host and general bounded-degree binary inputs remain open.

## A uniform prediction from one selection

Take k = ⌈2n/√d⌉. With probability at least 1−9^n exp(−4n), every
square submatrix has nullity less than k. Indeed a bad submatrix of
rank s has an invertible s by s pivot block. Mark each row and column
as absent, pivot, or remaining. For any fixed marking expose everything
except the remaining rectangle. If the pivot is invertible, rank s
forces the entire rectangle by the Schur complement, also for s = 0.
There are at least k² independent bits there, so the probability is
at most (1−p)^(k²) ≤ exp(−4n). Take a union bound over the markings.

Every n-set of labels therefore has rank at least n−k. Contract its
chosen identity coordinates to see the square submatrix on the
remaining rows. By extending smaller sets and restricting larger
ones, every set S has rank at least min(n,|S|)−k.

Consider any minor of rank r. Contract an independent basis of the
contracted labels of size c and discard the rest. Since c+r ≤ n,
any r live labels have rank at least r−k in the minor. Find the r
cheapest live labels by linear selection. Greedy accepts all but at
most k of them, so the symmetric difference is at most 2k. Apply
[exact repair](../repair/SAMPLE_POTENTIAL.md) with the
[general terminal solver](../general/FLOOD.md) to get the stated bound. The
algorithm is always exact, including on exceptional matrices. One
can check the rank condition for free and fall back to the general
solver there. The original-size bound also holds for the dual by
complementation and order reversal.

This extends the [dense random example](ATOM_BARRIER.md) to sparse
noise on an adversarial matrix. It also shows what to look for when
selection fails. A deficiency k forces a k by k or larger zero
rectangle **after pivoting**, with its entire original content
predicted by the other three blocks.

## A minor determines a rectangle

Here is the algebra behind the lower bound. It works for any binary
matrix. Let the minor have basis X of size a and remaining labels Y
of size b. Extend X to a full basis B by adjoining a basis of the
contracted labels, then extending through the deleted labels.
In coordinates at B the block with rows X and columns Y is determined
by the labelled minor. Its bits are precisely legal single exchanges
in the minor. The extension through deleted labels has zero coefficients
on Y. Write V = [I | M].

* Take U to be the X rows of the inverse of the basis matrix V_B.
  It has rank a. Choose a original row indices I₀ making U[:,I₀]
  invertible.
* Let W be the 2n by b matrix of fundamental dependencies for Y at B.
  Each column has a unit at its label and the basis expansion at B.
  Thus VW = 0. The bottom n rows R of W have rank b, since projection
  onto those coordinates is injective on the kernel of [I | M].
  Choose b indices J₀ making R[J₀,:] invertible.

**Claim.** Given B,X,Y,I₀,J₀, the minor, and the entries outside
I₀ × J₀, there is at most one compatible M with those valid choices.

Indeed compare two completions V₁,V₂, using the left test U₁ from the
first and the dependencies W₂ from the second. Then

    U₁ (M₁ + M₂) R₂ = U₁ (V₁ + V₂) W₂ = 0.

The V₂ term vanishes by dependence. In the V₁ term the contribution
from Y is the shared live block and the contribution from B is the
same block again. As the difference is supported on the rectangle,
the outer factors restrict to invertible matrices, forcing equality.
The decoder need never be given either factor. It can search.

## Counting even adaptively chosen minors

Write N for the flip mask. With high probability every rectangle
with both sides at least αn contains at least α²nd/2 flips. For each
rectangle the binomial mean is at least α²nd, so a Chernoff bound
and the at most 4^n choices suffice for growing d.

Fix the index sets above and a possible short description of a labelled
minor. Condition only on the entries **outside** the rectangle. The
claim forces at most one completion. The probability of that completion
and the required flip count is at most

    p^(α²nd/2) ≤ 2^(−α²nd log₂(n)/4).

This argument does not condition the independent bits on typicality.
Union bound over 2^O(n) index choices and strings shorter than
α²nd log₂(n)/8 bits. Relabelling, if necessary, costs O(n log n)
more bits and is absorbed because d grows. The decoder must be fixed
before the draw. It can even know the original A for free.

A host of size s with bounded degree, together with a minor specification,
uses O((s+n) log₂(2+s+n)) bits by listing neighbours and labels.
The same holds for a circuit of s wires after discarding unused gates.
For s ≤ nd the logarithm is O(log n), proving the size bound.
No conclusion follows about a representation that is allowed to change
the rank function while preserving enough decisions for the given order.

## Checks

[Lean](../../LinearMatroid/MinorRectangle.lean) proves the cross-test and
uniqueness implications for maps given the stated detection and
surjectivity properties, the minor deficit arithmetic and the
comparison budget inequality. Pivot existence, matroid translation,
probability and coding arguments are written proofs.
Run `python3 -B scripts/check_minor_rectangle.py` for all binary square matrices
through size three, testing 231,377 choices of full basis and nonempty
live blocks for collisions in the proposed decoding data.
