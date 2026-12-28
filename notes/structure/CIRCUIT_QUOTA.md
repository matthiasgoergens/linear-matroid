# How much can one nested solve certify?

Partition an arbitrary matroid into ordered batches. Without seeing
the weights we can compute the **componentwise largest normalised
quotas** for which every winner of the nested problem wins in the
original matroid, for every order. This is a shortest path problem.
It may take exponential structural work. Once the quotas are known,
one [nested solve](../heaps/DIRECT.md) certifies exactly the final quota's
worth of winners in at most 35n comparisons. The dual gives losers.

There is no flatness assumption on the cumulative sets F₀ = ∅,
F₁,…,Fₖ = E. Write q₀ = 0 and normalise each increment to lie between
zero and the size of the corresponding batch. The nested problem
imposes |I ∩ Fᵢ| ≤ qᵢ. Normalisation loses nothing since we can use
the actual nested ranks of the Fᵢ as quotas.

[The branching obstruction](../interleavings/BRANCH_BARRIER.md) gives a lower bound
even for many laminar projections with shared comparisons when the
family is fixed before the weights are seen.

[Optimising branching quotas](../heaps/BRANCH_QUOTA.md) gives an exact search
when the batches form a tree. A greatest vector need no longer exist.

## A circuit gives both a constraint and a counterexample

For every circuit C, let j be the last batch it meets. Impose

    qⱼ − qᵢ ≤ |C ∖ Fᵢ| − 1                 for every i < j.       (1)

**These inequalities are necessary and sufficient.** In particular,
the size of a safe increment can be much larger than one.

To see why, take a cheap prefix X ending at x in batch h. Its nested
rank is the minimum of qᵢ + |X ∖ Fᵢ|, by scanning the batches and
capping after each. Only the terms with i < h rise on adding x.
Thus x wins precisely when some i < h satisfies

    qᵢ + |X ∩ (Fⱼ ∖ Fᵢ)| ≤ qⱼ             for every j ≥ h.       (2)

If x loses in M, there is a circuit C ⊆ X through x. At its last
batch j ≥ h, (1) contradicts (2). Conversely if (1) fails put C
first with a last-batch element x last within C. The offending i
satisfies (2) at X = C since quotas never decrease. So x wins the
nested problem and loses in M. This is a concrete bad order even
when the violated inequality spans many batches.

Equivalently we have tested whether the nested matroid is a
[quotient](QUOTIENTS.md) of M. Every marginal of nested rank is
bounded by the corresponding marginal of M. In circuit language,
each original circuit must be a union of nested circuits.

## Optimising all quotas at once

Use vertices 0 through k. Add i → j of length |C ∖ Fᵢ| − 1 for (1),
and between consecutive indices add a forward edge of batch size
and a backward edge of length zero. All lengths are nonnegative.
Every feasible q is bounded above by the length of every path from
0 to the respective vertex. The shortest distances themselves
satisfy all inequalities by the triangle inequality. This proves
simultaneous optimality. For each circuit we need only the source
0 and the indices of occupied batches before j, since between
them the right side is constant and q is nondecreasing.

The same computation on the reversed dual batches is independent.
Both sets of certificates hold for the same strict weight order,
so their sizes add. As usual contract the winners and delete the
losers. We can search over all batch orders for free in this model.

## Lifting many independent pairs per slice

Write Dₛ for a direct sum of s parallel pairs. Suppose M excludes
Dₜ as a minor, t ≥ 2. Suppose also that each of p successive slices
contains a Dₜ₋₁ minor. Here a slice restricts to the current batch
after contracting all earlier batches. Then **p winners and p losers
can be certified in linear comparisons**.

First treat the case where the batches partition E. Take the closure
of each cumulative prefix, including the initial loops as a separate
zero-quota batch. This moves some later elements earlier. In their
old slices these elements were loops, so the Dₜ₋₁ witnesses survive.
Give the resulting flats F₀,…,Fₚ quotas 0,…,p.

For a circuit ending in layer j and each i < j, consider its rank
after contracting Fᵢ. It is positive by flatness. Its part outside
Fᵢ is cyclic there, since each element was spanned by the others
and remains so. It contains a circuit of size at least two as there
are no loops outside Fᵢ. **Its rank drops by at least one on
contracting the next layer.** Otherwise the circuit part and the
layer have additive ranks and are disjoint, since any shared element
is a nonloop. Their joint restriction is a direct sum by rank
submodularity. The layer supplies Dₜ₋₁ and the circuit part supplies
a parallel pair by contracting all but two circuit elements. This
would give Dₜ. Thus the initial rank over Fᵢ is at least j − i.
It is at most |C ∖ Fᵢ| − 1 by cyclicity, proving (1). Circuits of
initial loops are handled by the initial zero quota. Repeat in the
dual with the original batches reversed and closures taken anew.
The slices dualise and Dₜ₋₁ is self-dual.

The statement also applies when the slices are in a minor. Undo
the contractions by putting their labels into an initial zero-quota
batch and taking closures, and append the deleted labels to the last
batch. The last slice retains its witness by restriction. In the dual
swap the two roles. For p = 0 there is nothing to certify.

For t = 2 this recovers [paired lifting](PAIR_TOWER.md) directly on
the original ground set. For larger t the witnesses need only occur
inside their respective slices. They need not be independent of one
another across slices.

## Even high connectivity does not guarantee a large quotient

One nested quotient can be arbitrarily weak. In Dₛ, consider the very
last nonempty batch. A pair ending there forces qₖ ≤ 1 by (1) at
i = 0. The same holds in the dual. Splitting into components solves
this example with s comparisons.

Here is a stronger obstruction. For s ≥ 3 and k ≥ 1 take s disjoint
blocks of 2k labels. Give each block upper quota k and the root upper
quota (s−1)k. This is a laminar matroid on 2sk labels. It satisfies

    λ(X) = r(X) + r(E ∖ X) − r(E) ≥ min(k, |X|, |E ∖ X|).

Indeed, before applying the root quota the two ranks sum to at least
sk. If neither rank reaches the root quota we are done. Otherwise λ
is the other rank, which is at least the minimum of k and the size
of that side.

Every label belongs to a circuit of size k+1 within its block. Every
label also belongs to a cocircuit of size 3k+1. Take its whole block
together with k+1 labels of another block. The complement has rank
(s−1)k−1 and adding any missing label raises rank, so it is a
hyperplane. Apply (1) at i = 0 to a circuit through a label in the
last batch. **No choice of batches** can certify more than k primal
winners or 3k dual winners by a single universally safe nested
quotient in each direction. This includes arbitrary initial loops
in the quotient by placing them in a zero-quota first batch.

Taking s = k tending to infinity gives growing connectivity and
at most a 2/k fraction certified together. Yet a single branching
laminar solve is exact. Simply take the cheapest k of each block
and the cheapest (s−1)k of their union. The obstruction concerns
universally safe nested quotients, leaving adaptive projections and
other uses of the answers open.

[Lean](../../LinearMatroid/CircuitQuota.lean) checks the equivalence between
(1) and safety expressed by (2) and circuit containment, and proves
greatest feasible potentials from shortest distances. It also checks
the last-layer obstruction and the connectivity arithmetic. The rank
interpretation, slice argument and graph construction are written
proofs. [Python](../../scripts/circuit_quota.py) implements the optimiser.
Run `python3 -B scripts/check_circuit_quota.py` to compare with exhaustive
quota enumeration. It checks every single-element rank marginal for
201,194 quota vectors on 6,159 ordered partitions across all 2,053
labelled rank-three matroids on six elements.
