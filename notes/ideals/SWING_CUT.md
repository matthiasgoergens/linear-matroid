# Long sorted chains and small simultaneous switches

[One test per outsider](SLOT_TRANSFER.md) transfers local prefix
bounds across a sorted subset, allowing several long chains and
arbitrary cross comparisons.

[One tall chain](SWING_BRIDGE.md) permits arbitrary cross comparisons
when the other labels have bounded height.

Suppose the known weight order P is a disjoint union of sorted chains.
There can be arbitrarily many chains of arbitrary lengths. Let s be the
largest [simultaneous switch](../lower-bounds/SWING.md). Then an exact minimum basis
takes

    O(n log₂(2+s))

expected additional comparisons on **every** compatible input. More
generally the bound is O(n log₂(2+sw)) if every connected component
of the comparability graph has width at most w. This is a single
transcript result. The matroid can be arbitrary and the algorithm
does not assume that the switch bound survives taking minors.

For example consider two very long chains together with many short
ones. We can afford to merge the two long chains. Treating the short
ones separately risks mistakes, but their maximum length controls
how many, regardless of how much connectivity the two long chains
have with each other. We increase the number merged at later levels
of [sampled repair](../repair/SCALE_REPAIR.md), when fewer labels remain.

## A cut with one short shore

Write s(U) for the switch size restricted to subsets of U, using
the full instance. For any two ideals A,B put D = A minus B.
Then

    r(A)+r(B)−r(A∪B)−r(A∩B) ≤ height(D) s(D).              (1)

Indeed, grow I from A ∩ B to A by adding antichain layers of D
in topological order. For a step from I to J, the increase in
r(I)+r(B)−r(I∪B)−r(A∩B) is exactly the defect between J and I ∪ B.
Their first difference is the layer just added. By the
[rank formula](../lower-bounds/SWING.md#an-exact-rank-formula) that defect is
the size of a switch inside the layer. Sum from zero. The proof
even gives the sum of the individual layers' switch bounds.

In particular **ordinary matroid connectivity** satisfies

    λ(A) = r(A)+r(E minus A)−r(E) ≤ height(A) s(A)           (2)

whenever A is a union of comparison components. Both shores are
ideals. We may choose either shore, even when the other is very tall.

## The prediction at one scale

Use s ≥ 1, since at s = 0 all bits are already fixed by the singleton
test. For a positive integer t combine the t tallest components into
one big block and leave each other component in its own block. Break
ties publicly. Every cut that respects the blocks has a shore missing
the big block. That shore has height at most n/(t+1), since the sum
of the component heights is at most n. Thus **every block-union cut**
has connectivity at most sn/(t+1). If there are at most t components
there is only one block.

Project this same partition to any minor. Its cut bound survives,
because deleting or contracting an element cannot increase the
connectivity of the projected cut. For deletion the rank drop on its
own side dominates the total rank drop. Use duality for contraction.
No compatibility of the minor operations with the true winners is
required.

On m surviving labels, sort each projected block internally. A chain
cover of a component costs no comparisons to find by exhaustive search.
The big block uses at most tw known chains and the other blocks at
most w each. Balanced merging costs O(m log₂(2+tw)) comparisons.
Apply the [local cut predictor](../cuts/LOCAL_CUT.md). This uses the sorted
orders to solve one minor per block, and returns at most 2sn/(t+1)
wrong membership bits. In particular we do not assume the optimum
respects the partition.

## Paying for the merges

At depth j use t = s 16^j. Stop when this covers every component
and solve exactly by merging. At earlier depths use one
[shared square](../repair/SQUARE_REPAIR.md#four-corners) with p = 1/8, solving
the four filtered minors recursively at the next depth. It suffices
to compute t up to the number of components. Correctness follows by
backwards induction, even for a child that repeats the entire parent.

Let W_j be the expected sum of sizes at depth j. There are at most
4^j calls, each with error at most 2n/16^j. The square size estimate
of 2pm + 2 error/p yields

    W₀ = n,     W_{j+1} ≤ W_j/4 + 32 n/4^j.

Hence W_j ≤ (1+128j)n/4^j. The expected charge per label at depth j,
including filters, is O(log₂(2+sw)+j). Summing proves the claim.
All sampling uses fresh coins and all minors retain the original
comparison information within the chains.

## Allowing comparisons between the chains

The following more flexible test also suffices. The switch size s is
still measured on the **full** transcript. At each depth j before
the terminal level suppose deleting z_j ≤ Cn/16^j exceptional vertices
from the **transitively closed comparability graph** leaves components
of width at most w_j, where log₂(2+w_j) ≤ L(1+j) for L ≥ 1. The
exceptional sets can change with j. Take the terminal depth to be
the least j with s 16^j ≥ n and merge or sort the remaining labels
there. Its per-label sorting cost is O(log₂(2+s)+j).

Make the exceptions singleton blocks. Combine the t tallest remaining
components as before. For a block cut take the shore missing that
combined block. Remove the
exceptions from **both** shores before closing each part downwards
in P, giving ideals A,B. Each closure can add only exceptions, since
any two comparable nonexceptional labels lie in one component.
Thus |A ∩ B| ≤ z_j. Adding back the exceptions to their original
shores increases the sum of the two ranks over r(A)+r(B) by at most
z_j. The total rank is at least r(A ∪ B), so the original connectivity
is bounded by the defect in (1) plus 2z_j.

In A minus B the nonexceptional labels have height at most n/(t+1).
Layer just those labels by longest nonexceptional chain. Immediately
before a layer add its missing exceptional predecessors one at a time
in topological order. This is legal since all nonexceptional strict
predecessors of that layer have already been added. Finish with any
remaining exceptions. In the proof of (1) singleton steps cost at most
one, so the cut bound is

    sn/(t+1) + 3z_j ≤ (1+3C)n/16^j.

The same recurrence now gives O_C(n (log₂(2+s)+L)) expected
comparisons. With arbitrary z_j and fixed width bound w, the extra
charge from these exceptions is at most a constant times

    Σ_j 4^j z_j (log₂(2+sw)+j).

This follows by propagating each extra size term through the
geometrically decreasing recurrence. Thus a width-one decomposition
need not survive at every accuracy if the remaining exceptional
population is small enough.

## Scope

One can apply the result separately to an ordered sequence of such
instances, contracting whole earlier blocks for each later block.
Switches of a block minor lift by fixing that exterior order. More
generally one may discard some comparison information and recompute
the parameters on the weaker transcript. A switch bound from a
stronger transcript cannot simply be reused after doing this.

[Lean](../../LinearMatroid/SwingCut.lean) proves (1) and (2).
[ScaleRepair](../../LinearMatroid/ScaleRepair.lean) contains the single-element
connectivity inequalities and general repair accounting lemmas.
The algorithms, exceptional-vertex argument and end-to-end expected
comparison analysis here are written proofs. This does not give a
preparation for general matroids.
