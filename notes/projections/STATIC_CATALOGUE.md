# A fixed catalogue must essentially contain everything

The [prefix rank test](PRICE_MERGE.md) asks for easy matroids inside
the given matroid. There is a sharp distinction between choosing them
with and without seeing prices.

**Theorem.** Let C be any isomorphism- and restriction-closed class
missing a fixed finite matroid H of positive size s. Take M to be b
disjoint copies of H, with n = bs. Consider any catalogue of m members
N of C on those labels, each independent only on sets independent in M.
Call a nonempty price prefix P served when some entry satisfies

    r_M(P) − r_N(P) ≤ k.

For a uniformly random order the expected fraction served is at most

    O_s( ((k + 1 + log m)/n)^(1/s) ).                         (1)

Here m ≥ 1 and k ≥ 0. This includes random catalogues independent
of the order. Even choosing a different entry in hindsight at every
position fails for k = o(n) and log m = o(n). To guarantee a constant
expected fraction on every order at such accuracy, selecting a
subexponential catalogue requires Ω(n) expected comparisons. This is
a lower bound on the preparation step for this particular rank test.
It permits linear preparation and gives no superlinear lower bound.

## Proof

Fix one N. In every block i, N restricted to that block differs from
H and is weaker. Fix a witness Sᵢ independent in H and dependent in
that restriction. Whenever P meets the block in exactly Sᵢ, at least
one rank unit is lost. Losses add, since M has additive rank and N
has subadditive rank across blocks, even if N couples the blocks.

Draw t uniformly on [0,1], then include each label independently with
probability t. This gives exactly a uniformly random prefix length
from 0 through n and a uniform set at that length. For example, insert
a distinguished extra label of price t among n independent uniform
prices and take all its predecessors.

Conditional on t the witness events are independent, each with
probability at least u^s for u = min(t,1−t). For the count X of
witnesses and c = 1−1/e,

    Pr(X ≤ k | t) ≤ exp(k) E[exp(−X) | t] ≤ exp(k − cb u^s).

Union bound over the menu and cap at one. For
u ≥ (2(k+1+log m)/(cb))^(1/s) the bound is at most exp(−cb u^s/2).
The excluded endpoints cost at most twice that cutoff. Integrating
the remaining bound costs O_s(b^(−1/s)) by scaling. Discarding the
empty prefix costs a factor at most (n+1)/n. This proves (1).

For adaptive selection fix the coins, truncate after d comparisons,
and pool all menus from leaves reached by that depth. This costs at
most a factor 2^d in m. If a fraction δ is served in expectation,
take d equal to the ceiling of twice the expected comparison cost
divided by δ. Markov's inequality loses at most δ/2, so (1) forces
k + 1 + log m + d = Ω_{s,δ}(n). The case of zero cost is immediate.

## A connected example for laminar proposals

Use the six edges of the complete graph on four vertices, with forests
independent. This matroid is not laminar. Each triangle is a minimal
dependent set, so some quota set containing it must have capacity two.
That quota set cannot contain any further edge, since two triangle
edges and that edge form a tree. The triangles overlap without nesting.
Laminar presentations survive restriction by intersecting all quota
sets with the remaining labels.

One may truncate the direct sum by one rank unit. Every single block
still has its old restriction for b ≥ 2, and every prefix loses at
most one rank unit, so the proof works with k+1. This matroid is
simple and connected. Any two distinct edges can be included in a
basis of the old sum, and every such basis becomes a circuit. Yet an
exact linear comparison algorithm is immediate. Solve each six-edge
block and discard the dearest of the combined winners, as greedy
stops one place early. Thus even on this easy family the choice of
laminar proposals needs real information about the order.

[PriceMerge.blockLoss](../../LinearMatroid/PriceMerge.lean) checks
the addition of local losses given the two rank inequalities. The
probability bound and matroid constructions are written proofs.
