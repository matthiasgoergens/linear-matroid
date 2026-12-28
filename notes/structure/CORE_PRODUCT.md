# How much difficulty survives connecting the pieces?

Write Q(M) for the minimum worst-input expected number of comparisons
of an exact randomised minimum-basis algorithm. Use strict orders,
public tie-breaking and free unweighted computation. Write c(M) for
the number of connected components, including singleton components.

**Correction to the original connector discussion.** A connected
witness with large prescribed cores cannot be much easier per element
than the cores. On a useful scale we can also bound the cost in the
other direction.

## 1. A lower bound including the cost of connecting

Suppose M on n labels has a minor N₁ ⊕ … ⊕ Nₜ on n−k labels, with
each Nᵢ connected. Then

    Q(M) ≥ ∑ Q(Nᵢ) + k + t − c(M).

In particular Q is additive on direct sums. The excess
Q(M) − (n − c(M)) is nonnegative, additive on direct sums and
minor monotone. This also works for deterministic worst-case costs.

**The interval argument.** Order the contracted labels first in fixed
order, then the cores in disjoint consecutive weight intervals, then
the deleted labels in fixed order. Greedy on each core gives exactly
the part of the global answer there. Every comparison other than one
internal to a core has a fixed answer on these orders.

Give each core its own independent hardest prior. Such a prior exists
by finite minimax. Cache repeated tests and prune unreachable branches
to get a finite game of exact deterministic trees versus orders.
A Las Vegas algorithm is correct and terminates simultaneously on
all orders for almost every seed, since there are only finitely many.
The game has rational data and admits rational optimal mixtures.

Fix every other order and the random seed. Simulate the algorithm,
answering all tests except those internal to this core for free.
This gives an exact tree on the core, so its expected internal cost
is at least the value for that core. Average and sum. For deterministic
worst-case bounds instead answer internal questions by independent
adversaries, each keeping a branch of maximum remaining optimal depth.

**The extra term.** On any run the undirected comparison graph must
connect the endpoints of every exchange at the returned basis.
Otherwise we can reorder its comparison components, preserving the
transcript but making that exchange improving. Its component count is
therefore at most c(M). Collapse each core to a vertex and keep every
extra label separate. This graph has t+k vertices and at most c(M)
components, so at least t+k−c(M) comparisons outside the cores were
necessary. The algorithm must be exact on arbitrary orders even though
we measure its cost on interval orders. This distinction is essential.

Solving components separately gives the matching direct-sum upper
bound. Taking the Nᵢ to be all components of any given minor proves
the assertion about excess. For nonnegativity use the empty minor.

**More generally**, partition M into consecutive blocks in any fixed
order. In block i contract the union of preceding blocks and restrict
to i. Split these resulting matroids into connected components. The
same proof gives superadditivity of excess over all these pieces,
even when their direct sum is not a minor. Within each block use
one interval per component. All earlier labels are available to
greedy regardless of their internal orders.

## 2. Force many equally sized minimal obstructions

For an integer A ≥ 1 call M critical if Q(M) > A|M| but every proper
minor satisfies the opposite weak inequality. Critical matroids are
connected by additivity. For a critical s-element N,

    As < Q(N) ≤ (A+1)(s−1).

Indeed solve a deletion then insert the last label by the fundamental
circuit rule, with at most s−1 comparisons. The critical test is
available by free finite search using the game above.

**Transfer theorem.** Fix an integer d ≥ 1. If for every s each
connected member of a minor-closed class avoids every direct sum
of 2^(ds) critical s-element matroids as a minor, the class has a
uniform expected linear comparison bound. The summands can differ.

To see this work on a connected input and its minors. As in
[sealing](../general/SEAL.md#6-excluding-a-direct-sum), close a component the
moment its projection contains a critical minor. Choose such a
witness canonically in each closed block from its unweighted
projection. After sending the basis, forest degrees and trigger mask,
the decoder already knows each block and its witness size.

At every step of decoding the closing order consider the available
minimal closed blocks in the crossing partial order. They project
simultaneously as a direct sum, since there are no exchanges between
them. Among those with witness size s there are fewer than 2^(ds)
choices. Send s in unary (s−1 ones and a zero) and an index in ds
bits. This pays at most (d+1) times the block size, hence linear
total bits even for unbounded width. Coding **witness size** avoids
having to match the sizes of the surrounding blocks.

The rest is the direct-sum reduction. Send the trigger ranks as a
mask and use [price search](../prices/PRICE_CHAIN.md) with a sufficiently large
constant depending on d. Choose a feasible plan of minimum crossing
cover size. Solve terminal projections and the components after trigger
deletion at rate A, since none contains a critical minor. Reinsert
each trigger with a scan of its own block. The improving cut bound
charges the remaining misses to the crossing cover. Make this at most
n/96, then apply [prediction repair](../repair/PREDICT.md). For dual calls
complement the prediction on the corresponding primal minor with
reversed order. Disconnected original inputs split for free.

Equivalently, to establish linear comparisons it would suffice to
bound the simultaneous multiplicity of equally sized critical minors
in connected inputs by **any singly exponential function of their
size**, for one fixed A. This is a sufficient test, not a known
multiplicity bound for arbitrary matroids.

## 3. Hard connected witnesses with a matching upper bound

Suppose the class has no uniform linear bound. For each A take d=1.
The transfer forces a size s and t=2^s critical cores of size s in
one direct-sum minor of a connected member. By the
[connector theorem](CONNECTORS.md) we can choose a connected witness
K in the class with n=st+k and k ≤ 2t−2 extra labels. Then

    ∑ Q(Nᵢ) + k+t−1 ≤ Q(K) ≤ ∑ Q(Nᵢ) + O(n).

The lower bound is Section 1. For the upper bound solve the cores
independently and predict the forced orientation of each connector
(contracted means in, deleted means out). Use a lifted basis so the
contracted set is independent and the deleted set does not lower
rank after contraction. This is always possible by basis extension.
The prediction is the exact answer for an order moving those k
labels to the indicated extremes while preserving the relative
order on all cores. Moving a single label changes an optimum basis
by at most one exchange, by the fundamental circuit rule relative
to the optimum without that label. Thus the prediction differs in
at most 2k bits. Equivalently one can move connectors one at a time
back to their real positions.

Use [single prediction repair](../repair/REPAIR_FRONTIER.md). Its expected cost
is O(n + k b log₂(2b)) for b = 1 + log₂(1 + log₂ n). Since
n ≤ (s+2)2^s, b = O(log₂(2s)) and b log₂(2b) = O(s), this costs
O(n). There is no recursive assumption on the cost of the critical
cores in this repair bound.

In particular **Q(K)/n = A + O(1)** with absolute constants.
Indeed s ≥ A+2 by the critical upper bound, so dilution costs less
than two comparisons per label. Even that loss tends to zero as
A grows, since mergesort gives A < ⌈log₂ s⌉. Thus s must grow,
and connecting exponentially many such cores preserves their mean
difficulty per element up to a bounded additive error.

This locates where a superlinear cost would already have to occur.
The connected witness can be solved to within linear overhead once
we can pay for its cores. The argument does not explain how to solve
one critical core cheaply or how to recover an arbitrary ambient
instance from a witness.

## Lean scope

[CoreProduct.lean](../../LinearMatroid/CoreProduct.lean) restricts an
adaptive two-factor comparison tree to either factor, proves the
product lower bound for rational priors given the individual bounds
and a pointwise extra charge, and checks the header and dilution
arithmetic. Iterate the two-factor argument for multiple cores,
retaining the extra comparisons separately. Finite minimax, the
comparison graph argument, matroid reductions and asymptotics are
written proofs.
