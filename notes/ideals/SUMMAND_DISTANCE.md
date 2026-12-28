# How many whole summands survive a rank approximation?

Let M and N be matroids on the same finite labels. Measure the error by

    e(X) = r_N(X) − r_M(X),      d = max e − min e.

For a one-sided approximation this is just the maximum absolute error.
For two-sided error bounded by a, use d ≤ 2a.

**Theorem.** If M is a direct sum of t matroids on specified disjoint
blocks, then N has a minor equal, label for label, to the direct sum
on at least t − 2d of those blocks. The blocks can have different
sizes and arbitrary internal structure. Only labels outside the
retained blocks are contracted or deleted.

For any fixed nonempty matroid H write p_H(M) for the largest number
of disjoint copies of H occurring together as a direct-sum minor. Then

    |p_H(N) − p_H(M)| ≤ 2d.

Indeed taking the same minor on both sides replaces e(X) by
e(C ∪ X) − e(C), where C is the contracted set. Its range cannot
increase. Apply the theorem in both directions. The same argument
applies to packing summands from any specified family of nonempty
matroids.

## Proof

For a subset X of one block and A disjoint from that block, write

    gain(A,X) = e(A ∪ X) − e(A).

As A grows outside the block, gain can only decrease. The N marginal
decreases weakly by submodularity and the M marginal stays r_M(X).
We need no assumption about how the error behaves inside a block.

**First pass.** Start with C empty. Visit each block once. If some
subset X of the block has positive gain at C, add X to C and discard
the block. Otherwise keep the block for the second pass. Each discard
raises e(C) by at least one, so there are at most d. At the end every
subset of every surviving block has nonpositive gain at C, since
subsequent additions could only decrease that gain.

**Second pass.** Fix C. Start with Y = C and no accepted blocks.
For each surviving block, if some subset X has strictly negative gain
at Y, reject the block and add X to Y. Otherwise accept the block
and add the entire block to Y. In the latter case every subset has
gain zero at Y by the first pass. Hence e(Y) never increases and at
most d blocks are rejected.

For each accepted block every subset had gain zero at **every**
context between C and the Y just before acceptance, by monotonicity
and the two endpoint tests. Take any subset Z of the accepted labels.
Replay the acceptances in order, adding just the part of Z in that
block and skipping all rejections. All these contexts lie between
the tested endpoints, so e(C ∪ Z) = e(C). Consequently

    r_{N/C}(Z) = r_M(C ∪ Z) − r_M(C) = r_M(Z).

Only C is contracted. The negative witnesses in Y are deleted.
This distinction lets the two passes work even when contracting
another witness would destroy earlier acceptances.

[Lean](../../LinearMatroid/SummandDistance.lean) proves both passes and
the labelled rank identity in `recover` from the rank axioms.
The packing corollary and the sharpness argument below are on paper.

## The constant two is best possible

Take M to be t independent parallel pairs, with t ≥ 2d + 1.
Allow up to d extra elements beyond independence, then truncate
to rank t. This gives N with

    r_N(X) = min(|X|, r_M(X) + d, t).

For the first operation take the matroid union with a uniform
rank-d matroid. A maximum independent subset of X in M can be
supplemented by any d remaining labels, or all if fewer. The error
ranges from zero to d, attained at a union of d whole pairs.

Every set of size at most min(t,2d+1) is independent in N since
it meets at least half as many pairs as its size. A minor with
s ≥ 2 independent parallel pairs needs a contracted set of rank
c ≤ t − s. Replace that set by a basis. Adding both labels of one
surviving pair to this basis gives a dependent set of size c+2 ≤ t.
Thus c ≥ 2d and s ≤ t − 2d. The same bound for s ≤ 1 is automatic.
Contracting d whole pairs and retaining t − 2d other pairs achieves
equality. This gives sharpness even for a relaxation of equal rank.

## What this means for comparisons

For H a parallel pair, [the price algorithm](../prices/PRICE_CHAIN.md) costs
expected O(n log₂(2+p_H(M))) comparisons. So finding any N with
p_H(N) ≤ k and error range d gives an O(n log₂(2+k+d)) bound by
running that algorithm directly on M. Conversely, approximating M
to bounded error by a matroid excluding a fixed number of pairs
does not expand this class. The same obstruction holds for direct
sums of larger circuits.

[Essential ideals](ESSENTIAL_IDEALS.md) explains how to apply this
even if the approximation is tested only on possible prefixes.
The conclusion concerns a structural parameter. Independent pairs
themselves take just one comparison per pair.
