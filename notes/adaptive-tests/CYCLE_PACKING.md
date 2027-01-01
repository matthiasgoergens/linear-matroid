# Paying for disjoint cycles across blocks

[The shared-row rank formula](ROW_CONTRACTION.md) extends to arbitrary matroids. Asking when each row becomes spanned gives a contraction certificate from the relaxed optimum.

Consider the union of graphic matroids on overlapping label sets with
O(n) total edge occurrences. A label has the same weight in every
operand. We seek a cheapest maximum set that can be assigned to the
operands so that each receives a forest.

Partition the edges **inside each graph** into blocks of at most b
edges. Vertices can be shared freely. Let k be the sum over graphs of
the maximum number of vertex-disjoint simple cycles using more than
one block each. Count parallel pairs as cycles. Write H = 1 + log* n.

**One partition.** For constant b, exact optimisation costs expected

    O(n + k H log₂²(2H))

comparisons on every input. In particular we get linear comparisons
for girth Ω(H log₂²(2H)), by using singleton blocks and discarding
isolated vertices. The girth restriction need only hold for cycles
crossing blocks. One can replace every edge of a high-girth graph by
a triangle with a private third vertex, for example. Keeping each
triangle intact allows linearly many disjoint triangles.

**Many scales.** Linear comparisons also suffice if for some fixed
η > 0, at every b ≥ 2 we can achieve

    k(b) = O(n / log₂^(1+η)(2+b)).

All results permit frame operands and their duals, even over different
fields. Count only **balanced** cycles, defined below. We can take
minors and duals of the resulting union at original size. There is
no restriction on ball growth or on how the operands overlap.
Unweighted computation, including finding the partitions, is free.

## A relaxation with an exact error formula

Represent a frame operand by a matrix with at most two nonzeros per
column. Regard a two-entry column as an edge on its two rows. A
one-entry column pins its row, and a zero column is a loop of the
matroid. In a connected component a vector in the left kernel is
determined by one coordinate, propagated along a spanning tree.
A simple cycle is balanced if propagation around it gives multiplier
one. A component has rank its vertex count minus one exactly when
it has no pin and every cycle is balanced. Otherwise it has full row
rank. This follows by checking each nontree edge after propagation.
Ordinary oriented incidence matrices have every cycle balanced.

For each block i and row v independently multiply all entries of
that row in that block by an indeterminate t(i,v), working over the
rational function field. A cycle wholly in one block keeps its
multiplier. On a simple cycle changing blocks at v, the two factors
at v cannot cancel, since the cycle visits v only once. Hence exactly
the balanced cycles that cross blocks lose their balance. Call these
the broken cycles. With singleton blocks on an ordinary loopless graph
the relaxed independence rule allows one cycle per component, the
bicircular matroid.

Let d(X) denote relaxed rank minus original rank on an edge set X.
It counts the originally balanced, unpinned components containing
a broken cycle. Let p(X) be the largest packing of vertex-disjoint
broken cycles present in X, even in pinned or unbalanced components.

**Claim.** The maximum number of new greedy winners over all orders
is exactly p(E). The maximum number of lost winners is p(E) − d(E).

Indeed 0 ≤ d ≤ p. For X ⊆ Y take a maximum packing in X.
Each component counted by d(Y) touching a packed cycle contains
that whole cycle and its X-component. The latter is counted by d(X),
since balance and absence of pins pass to subgraphs. Distinct touched
components give distinct charges. Each untouched component contributes
a fresh cycle to the packing. Thus

    p(Y) − p(X) ≥ d(Y) − d(X).

Summing positive increases of d along any flag costs at most p(E)
since p is monotone. Conversely present a maximum packing first,
cycle by cycle. Closing each cycle creates a new winner. The difference
between gains and losses on every complete flag is d(E). This proves
both equalities. For example two disjoint triangles followed by a
bridge give two gains and one loss with singleton blocks.

## Implementing the relaxed rank with small tables

For X_i the selected columns of block i, and V the rows, we have

    relaxed rank(X) = min over Z ⊆ V of
        |Z| + Σ_i rank A[V−Z, X_i].                            (1)

To see this, expand a square minor by its column blocks. Each partition
of its rows among blocks gives a distinct monomial in the t(i,v),
with coefficient up to sign the product of the corresponding original
minors. Thus the largest nonzero minor has size the maximum number of
distinct rows assignable to blocks, independently in each block's row
matroid on X_i. Conversely choose column witnesses for each independent
row set and combine them in that expansion. The matroid union rank
formula on rows gives (1).

Write V_i for incident rows. Each summand is the rank in the original
block augmented by unit columns on Z ∩ V_i, minus |Z ∩ V_i|, by
quotienting out those coordinates. Hence (1) is a submodular minimum
over shared bits with modular corrections and rank tables of arity
at most 3b. Total arity stays linear even at high vertex degree.
For a dual operand complement all input and auxiliary bits in (1)
and add the usual modular term and constant. Complementing every
argument preserves submodularity. Equivalently use dual local ranks
and adjust modular terms.

## From one operand to exact comparisons

Replace all operands in the union rank formula. The resulting rank
is again a matroid union rank. By [projected variation](PROJECTED_VARIATION.md)
the two directed error bounds add, even after minimising over the
shared bits. Dualisation reverses the flag and complements the answers,
preserving the two-sided bound. The projected prediction has at most
2k wrong bits. On minors put the contracted elements first and the
deleted elements last in a common order. Restriction to the middle
cannot increase the count.

For constant b solve the relaxed problem exactly by
[small tables](ROUTE_TIMES.md). Repair the prediction by
[sampling to the error density](../repair/SAMPLE_POTENTIAL.md)
with terminal rate L = O(H log₂(2H)) from
[future trees](../general/FUTURE_TREES.md). This gives the first bound.

For the many-scale version let m be the current number of live labels.
Fix a small constant q > 0. Take α = 1/(1+η) and
log₂ b of order (n/m)^α with constant large enough that 2k ≤ q²m/2.
Cap b at the largest operand size if necessary, using whole operands
then. We need only a prediction on the relaxed instance.

Here are the costs, to avoid using the coarse width bound for large
tables. Use §2 of [frame routes](FRAME_ROUTES.md) with all pairs
allowed inside each augmented block. Ordinary inversion matching
on each local greedy refinement gives no local loss and at most one
incoming and one outgoing unit per incidence. Take T = O_q(n/m)
large enough for stranding and length loss at tolerance δ ≤ q²/56.
With O(b) choices per local link and O(T²) per port transition,
the public log degree is O(T log₂(2+bT)). The time histogram has
O(nb) requests, costing O(m log₂(2+nb/m)) bits. Thus the prediction
bound in §3 there costs O_q(m (n/m)^α), including the cubed logarithm
of the public log degree. Expected bit error is at most q²m/2 against
the relaxed answer and q²m against the true answer.

Run [square repair](../repair/SQUARE_REPAIR.md) on the original
matroid. At most four children have combined expected size at most
4qm. Their expected sum of sizes to power 1−α contracts by a factor
at most 4^α (4q)^(1−α), strictly below one for sufficiently small q.
Summation gives the linear bound.

## Checks and scope

[Lean](../../LinearMatroid/CyclePacking.lean) proves the packing
inequality and both variation bounds for abstract witnesses, and
transfers them through a common submodular minimisation. Instantiate
witnesses by broken cycles, live by containment, ok by original
component balance without pins, apart by distinct components and
disj by vertex disjointness. The graph rank identities, attainment,
determinant expansion and comparison analysis are written proofs.

[The small test](../../scripts/check_cycle_packing.py) uses signed
multigraphs. It checks (1) against symbolic propagation and maximises
positive variation by subset dynamic programming on every restriction.
The packing number can be linear even when the full rank gap is one.
The argument gives no general linear bound in that regime.
