# Hiding arbitrary binary matroids by translation

[Matrix translations](MATRIX_ROUNDS.md) reach this exponent up to o(1) for pair comparisons even when the task is saving any constant fraction of the bits of the optimum.

For any fixed R ≥ 1, exact minimum basis optimisation in R comparison
rounds requires worst-input expected work

    Ω_R(n^(1+1/(2^R−1))).

This gives quadratic, 4/3-power and 8/7-power lower bounds in the
first three cases. It holds even for binary matroids supplied as
two disjoint bases, with unweighted computation free. The same result
holds for batches of unordered multiset selections, charging only the
total quota, and for prediction with sufficiently small expected
Hamming error δ_R n. Constants depend on R. **On this promise family**
R rounds suffice at the stated scale and R+1 rounds suffice with O(n)
comparisons. No such upper bound on arbitrary orders is claimed.

The starting point is the [quadratic one-round example](../adaptive-tests/SHIFT_PAIRS.md).
Its early selectors make each target parallel to a hidden partner.
We replace the parallel pair by **any** binary child matrix, repeated
in many copies. Two target labels can share a copy at only one shift.
Compared with [lattice blocks](LATTICE_ROUNDS.md), the price of the
better exponent is that selectors consume a constant fraction of
the labels at each level. Lattice blocks still give the stronger
accuracy range for prediction.

## One lift

Let C be a b-by-2b binary matrix with columns Cⱼ partitioned into
bases A,B. Choose p = 3^k ≥ 2b. Use the field of p elements as an
index set G and choose distinct λⱼ in it. Its additive group has
coordinates over F₃. For hidden t in G translate index a of label j by

    a ↦ a + λⱼ t.

For two different j the difference of translations determines t.
For the same j the translation is injective for every t.

As in the one-round example, use F₄ with ω² = ω+1, and view each
coordinate as two binary coordinates in the basis 1,ω. In F₄^G let
uₛ(a) = ω^(s·a), where the dot product uses the F₃ coordinates.
These p vectors form a basis. Pairing uₛ with u₋ₕ gives 1 for s=h
and zero otherwise by summing over a differing coordinate.
Write Tⱼ for the translation taking eₐ to e_(a+λⱼt). Then

    Tⱼ uₛ = ω^(−s·(λⱼt)) uₛ.

Use two spaces of arrays over F₄, U with 2b rows indexed by j and
V with b rows, both with columns indexed by G. Write j⊗x for placing
x in row j, and Cⱼ⊗x for placing x in the rows marked by Cⱼ.
Make the following labels, with c ranging over 1,ω.

* Targets (c j⊗eₐ, 0).
* Selectors (c j⊗uₛ, c ω^z Cⱼ⊗uₛ) for z=0,1,2.
* Give each z=2 selector a private extra binary coordinate set to
  one, and add a separate unit label called its mate.

There are 20bp labels in binary dimension 10bp. The first basis
contains all targets, all mates and the z=1 selectors for B.
Indeed the latter project to a basis of V. The second contains
all z=0 and z=2 selectors and the z=1 selectors for A. Private
coordinates isolate the z=2 terms. The z=0 terms project to a basis
of U, and subtracting the matching z=0 terms from the z=1 terms
gives a basis of V by the nonzero scalar ω−1 and the basis A.

Put the mates first, followed by the selector with z=−s·(λⱼt) for
each j,s,c. These early elements are independent. Modulo the mates
they span precisely the graph of

    F(x) = Σⱼ Cⱼ⊗Tⱼ(xⱼ).

Thus contraction takes the quotient by this graph, implemented by
(x,y) ↦ F(x)+y. Target (j,a,c) now has image c Cⱼ⊗e_(a+λⱼt).
For each fixed translated address and c, these are exactly the
columns of C. Different addresses and multipliers occupy independent
binary coordinate spaces. There are 2p copies. Put the targets in
contiguous copy blocks, then the remaining selectors. All those late
selectors lose, as the targets span the quotient. The child answers
are read directly from the parent answer.

## One fewer round on every untouched copy

Give each copy an independent order from a public child law, choose
t uniformly, and order the copies independently of their interiors.
Order the two groups of auxiliary labels publicly given t. Two
distinct targets are in the same copy with probability at most 1/p.
For a first batch of q comparisons, the expected number of touched
copies is at most q/p. Give the decoder the shift, block order
and entire interiors of touched copies after the batch.

Every untouched copy still has its original independent law. Freeze
the first batch, the exposure and all other copies, leaving just one
untouched child random. The remaining algorithm on that child can
be simulated in one fewer round, charging only comparisons inside
the child. Comparisons across blocks are already determined. Summing
the child costs counts no comparison twice. This argument includes
arbitrary interleaving of the later work on different children.
For exact optimisation one can therefore transfer any distributional
child lower bound T in R−1 rounds into a parent bound of at least

    E q + T max(0, 2p − E q/p) ≥ 2p min(p,T).

For example a strategy that tries to discover the split immediately
still pays for solving every untouched copy in one fewer round.

## Multiset selections

We can let a query request the k cheapest or dearest occurrences of
an arbitrary multiset, returned unordered, and charge k ≥ 1. Only
the answer is revealed. Use a fresh independent uniform time in [0,1]
per child to order the blocks. Count children with times in [1/4,3/4]
as middle. There are p in expectation. Reading time backwards works
for a top-end request.

**Claim.** A fixed query can require inspection inside at most O(k/p)
middle children in expectation. Only one block can contain the cutoff,
and even there a single distinct queried target needs no inspection.
The issue is a query spanning many targets which can collide in
different ways in different shifts.

Truncate each target multiplicity at k, which cannot change the
answer. Write ℓ for the number of distinct queried targets and W
for their total mass. Skip ℓ < 2. At a fixed shift t let h be the
number of occupied copies, gᵢ their positive masses and Gₜ the sum
of masses of copies containing at least two distinct queried targets.
Write Xₜ for the sum of products of multiplicities over **ordered
distinct** target pairs sharing a copy. Then

    Σₜ Xₜ ≤ W²,     Σₜ Gₜ ≤ (ℓ−1)W,     Σᵢ gᵢ² ≤ kW + Xₜ.

All three follow by counting pairs, since each pair can coincide at
most once. With fₜ = min(1,Gₜ/h), we have Σₜ fₜ ≤ 3W. Indeed for
h ≥ ℓ/2 use 2Gₜ/ℓ. For h < ℓ/2 each such shift consumes at least
ℓ−h > ℓ/2 distinct unordered pairs, so there are at most ℓ such shifts.

Let Y be the mass of occupied copies with time below 1/4 and J the
number remaining. A middle hit requires Y < k, even with auxiliary
labels in the query. By the mean W/4 and variance at most
(kW+Xₜ)/4, Chebyshev gives

    Pr[Y < k] ≤ 16(kW+Xₜ)/W².

For W < 8k the bound is trivial. Conditional on the early flags, the
remaining occupied copies are uniformly ordered. For a particular
remaining copy the insertion position among the others is uniform,
even conditional on their relative order. At most gᵢ positions can
put the cutoff inside that copy, since the preceding mass increases
strictly. A union bound gives at most min(1,Gₜ/J) for J > 0. For
J = 0 there is no hit.

The conditional probability of Y < k given J increases weakly with J
by coupling uniform subsets using a permutation. Its product with
1/(J+1) therefore has expectation at most the product of expectations,
by expanding differences on independent copies. The binomial formula
gives E[1/(J+1)] ≤ 4/(3(h+1)). Applying both the trivial bound and
1/J ≤ 2/(J+1) gives

    Pr[middle hit | t] ≤ 3 fₜ Pr[Y < k]
                       ≤ 48 (kW fₜ + Xₜ)/W².

Sum over shifts, using k ≥ 1, then divide by p. This proves the claim
with constant 192. It extends the [single-batch argument](SELECTION_BARRIER.md)
to unbounded child sizes. Expose all nonmiddle children and all hit
children. Which child needs inspection is determined by the block
sizes in the query and their order, before exposing any interiors.
Later selections likewise require a subquery in at most one child,
with quota at most the original one. Thus the one-fewer-round argument
still works, with at least p−192 E q/p untouched middle children in
expectation for total first quota q.

## Iterating the reduction

Start with a fair parallel pair at height zero. Fix integer L ≥ 1.
For a child of m = 2b labels, choose the least power of three
p ≥ mL. The parent has n = 10pm labels. On the height-R law just
described, every R-round algorithm obeys

    E work + L E Hamming error ≥ c_R n L,     c_R = 10^(−R)/192.

At height zero no query is allowed and the expected error is one.
In the induction step charge the child price T = c_(R−1) mL on each
untouched middle child, including its errors. Since 192T ≤ p,

    E q + T(p − 192 E q/p) ≥ pT = c_R nL.

This applies to arbitrary masks and all randomised algorithms,
including those returning different error rates on different children.
In particular any expected error at most c_R n/2 forces Ω_R(nL) work.
These accuracy constants are deliberately conservative.

For fixed R the size is Θ_R(L^(2^R−1)) by the recurrence. For any
large even input size choose L of order n^(1/(2^R−1)) with a small
enough constant that a root fits. Repeat independent roots in direct
sum with public block order to cover at least half the labels and pad
the rest by parallel pairs. Charge the inequality to each root using
the same freezing argument. This proves the announced bound, for
example with δ_R = c_R/4.

For exact optimisation the growing-round constants also give a
quantitative bound. At proposed work Cn take L = ceil(500(C+1)10^R).
The root size is at most (60L)^(2^R) by induction. Thus whenever

    2^R (R + log₂(C+2) + 16) ≤ log₂ n,

a root fits and the bound above contradicts the budget. For fixed C
this forces R ≥ log₂ log₂ n − log₂ log₂ log₂ n − O_C(1) for a
worst-case round cap. The [lattice proof](LATTICE_ROUNDS.md) handles
constant error and expected rounds without this loss of accuracy.

## What the next round buys

On the promised orders the split of one parent takes O(log p)
comparisons in **one batch**. Choose one nonzero λⱼ. Compare a fixed
target to the z=0,1 selectors for j and each standard unit frequency
with multiplier 1. Exactly the early selector of each triple precedes
the target, so these replies give every coordinate of λⱼt and hence t.
This determines every early and late label and the child groups.
The algorithm never needs the order among groups.

Use one round per height, in parallel over parents. After R rounds ask
all actual leaf comparisons in one final batch. Total work is O(n)
even with growing R, since only one fifth of each parent's labels go
into children and the split cost is linear or less. To stop in R
rounds instead, at height one ask also all possible paired comparisons
over all p shifts in the split batch. This costs O(p²) per height-one
parent, where p < 6L, so the total is O(nL). For fixed R this matches
the lower bound on the promise. It also illustrates the limit of this
method for our main question. The very selectors used to hide copies
provide a cheap adaptive way of finding them.

## Checks and scope

[Lean](../../LinearMatroid/TranslationLift.lean) checks the graph kernel
identity from cancellation, uniqueness given the translation difference
law, a round-elimination accounting step and the scaled quota sum.
[Earlier Lean](../../LinearMatroid/ShiftPairs.lean) checks the fair
bit argument. The finite-field construction, distributional induction,
conditional probabilities and size calculations are written proofs.

[Python](../../scripts/check_translation_lift.py) constructs the binary
columns, checks both bases in the small examples, verifies early
independence and compares actual greedy output with the predicted
union of child answers. It also tests three shifts of a 48,600-label
parent whose child is itself a 60-label lift.
