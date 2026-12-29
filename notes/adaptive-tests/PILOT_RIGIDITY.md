# When every scaled pilot is just restriction

[Matroid freedom](PILOT_FREEDOM.md) bounds how many sampled copies can win. On two binary bases with blocks of size at most s contained in individual bases, only O(sn/q) labels can reach the majority threshold.

There are binary matroids of rank m on 2m labels, supplied as two
disjoint bases, with the following property in **both orientations**.
Delete or contract any labels and partition the rest into blocks,
subject to

    number removed + largest remaining block size ≤ m/100.

Use **any exact** [block presentation](BLOCK_PILOT.md#result) of
this minor. Choose any sample of blocks. Increase the multipliers
of the retained local terms arbitrarily from one, leaving the shared
cost alone. The resulting rank on **every subset of the sample**
is the ordinary rank of that subset in the minor. Even knowing the
whole order when choosing the presentation cannot help.

In particular each forced count in [threshold prediction](PILOT_THRESHOLD.md)
is zero or one, regardless of the sampling coins. With q ≥ 3 the
majority test returns the empty set, missing every winner. Reversing
in the dual gives the opposite constant prediction after complementing.
At q = 2 the threshold is one and the test instead reports ordinary
sample wins.

This concerns the actual counts, strengthening the distinction
between [price bounds and pilot error](ATOM_BARRIER.md). It gives
no lower bound for general optimisation. Indeed the same examples
allow expected linear comparisons by a uniform approximation.

## A certificate for a single label

Fix x and its block B. Find a basis I containing x, and fundamental
circuits of outsiders relative to I such that

* each selected circuit meets B exactly in x, and
* their intersection is {x}.

The basis can differ for every x and B. For an eight-label example
take the four binary unit vectors and the four vectors of weight
three in dimension four. The [checker](../../scripts/check_pilot_rigidity.py)
verifies all 112 choices of orientation, marked element and one
blockmate by enumerating bases and computing ranks.

Write c(X,z) = g(z) + f(X,z) for the objective, where f is the
sum of the local terms. Both c and f are jointly submodular. Also
f ≥ 0, f(∅,z) = 0, and f is nonincreasing in z by diminishing
returns from empty visible input.

For a selected circuit C take any minimiser z. Removing x leaves
the rank unchanged and subtracts exactly f({x},z) from the cost
because its block has no other member in C. Thus f({x},z) = 0.

All selected circuits are tight for the same modular lower bound
p(X) = |I ∩ X| on rank. The joint slack c(X,z) − p(X) is nonnegative
and submodular, so its zeros are closed under intersection. The same
holds for zeros of f({x},z) as a function of z. Intersect all the
chosen pairs. We obtain a minimiser z_x at {x} with

    f({x},z_x) = 0,     g(z_x) = 1.                           (1)

In particular, even in an otherwise unrestricted presentation,
the scaled singleton rank is one. Diminishing returns bounds x's
scaled increment by one over *any* earlier sampled labels.

## All ranks simultaneously

Suppose every x has a certificate. At X take its greatest hidden
minimiser z_X. For x ∈ X we have z_x ⊆ z_X. Indeed uncross the
two joint minima at nested visible inputs. The intersection and
union have the same respective visible inputs, so both must be
minima too. Greatestness at X proves the inclusion.

Thus every singleton in X has f({x},z_X) = 0. By subadditivity
and nonnegativity f(X,z_X) = 0, so all local terms vanish there.
Increasing their coefficients cannot lower the minimum, and z_X
still attains it. For omitted blocks the visible input is empty
and their terms are identically zero. This proves the claim, also
for samples enlarged to force an external block.

The argument only needs isolation for the **sum** of local terms.
It therefore also applies to overlapping nonnegative terms when
each x together with all its co-occurring labels fits the block
size budget, for coefficient increases on the tested input.

## The sensitivity criterion is saturated

For the [forced demand](FORCED_DEMAND.md) analysis restrict to the
greatest full minimiser as usual. Take consecutive greatest prefix
minimisers T,U. Write W for winners arriving between the corresponding
prefixes. Repeated minimisers can be dropped because g(z_X) is
the prefix rank. The demand increment on the whole layer in B
equals |W ∩ B| by prefix tightness and zero local cost.

For any sample take K to be the sampled winners in W. Inside
[T,U] test z = T ∪ ⋃_{x∈K} z_x. The increase of g is at most |K|
by (1) and subadditivity. At z all earlier winners and all of K
have zero local cost, jointly as well as individually. Thus in
every sampled block demand has increased by its entire layer
increment. The overload is at least (q−1)|K|. This is also an
upper bound since the increase of g dominates the sum of all
demand increments by tightness at T. For q > 1 equality forces
the full increment in every sampled block and zero increment in
every unsampled one.

Consequently the total overload is exactly (q−1)|G ∩ S| for true
winners G and sampled labels S. Switching a block on increases
its own demand at the maximiser by **all** its winners. The sum
in the sensitivity criterion, including the factor 1−1/q, is
(1−1/q)|G|. No choice of alternative assignments fixes this.

## Why a random binary matrix works

Draw m by 2m independent fair bits. Fix a marked x, a contraction
set C and an excluded set D disjoint from C and x, with
|C|+|D| ≤ m/100. Put deletions and the other members of x's block
in D. We seek the certificate in the restriction avoiding D after
contracting C. A basis there will also span the other blockmates
because it will span the entire quotient space.

Condition on the columns in C. In the quotient by their span the
other columns are still independent uniform vectors, of dimension
r between 0.99m and m. The probability that x vanishes is 2^(-r).
Reserve ⌊m/2⌋ untouched columns outside C,D,x. The remaining pool
excluding x has at least 1.49m−1 columns. Failure to span has
probability at most 2^(m−1.49m+1) by testing all nonzero linear
functionals. If it spans and x is nonzero, extend x to a basis
using the pool, without reading the reserve.

In basis coordinates each reserve column has independent fair bits.
For each other basis member y the probability that no reserve
column has a one at x and zero at y is (3/4)^⌊m/2⌋. Take all reserve
columns with a one at x. Except with probability at most
m(3/4)^⌊m/2⌋, their fundamental circuits intersect exactly in x.
Each omits D. In particular every circuit avoids the blockmates.

The count of marked choices is at most

    2m Σ_{j≤m/100} binom(2m,j) 2^j ≤ exp(0.071m + o(m)).

Use binom(N,j) ≤ (eN/j)^j. All three failure terms beat this bound,
including the reserve term with exponent −0.1438m or smaller up
to rounding. Thus the assertion holds simultaneously with probability
tending to one. Conditional on full row rank the row space is uniform
and so is its orthogonal complement. The same conclusion holds
for the dual by a union bound. Finally the two prescribed halves
are bases with probability bounded below by a positive constant,
since each square matrix is invertible with probability
∏_{i=1}^m (1−2^(-i)). Conditioning on this event preserves the result.

We can simultaneously impose [near-uniformity](ATOM_BARRIER.md#the-same-inputs-admit-a-cheap-approximate-presentation)
on all m-subsets. Selecting the cheapest m then misses only O(√m)
winners on every order. This explains why the obstruction calls for
an approximate presentation or different sample operation.

## Proof scope

[Lean](../../LinearMatroid/PilotRigidity.lean) derives a singleton
minimiser from isolated deletions and a common modular lower bound,
combines the minimisers, and proves invariance of the projected
optimum under any pointwise increase vanishing at zero local cost.
The translation from fundamental circuits, the sensitivity calculation
and random construction are written proofs.
