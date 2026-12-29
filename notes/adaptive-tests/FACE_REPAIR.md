# Redistribute sampled demand while keeping tight prefixes

[Forced demand](FORCED_DEMAND.md) bounds sample error using only the demand trapped in each resource set. A block contributes in expectation only when its own sampling coin changes its demand at the maximiser.

Give each pair of labels a private seat. They can also compete for
places in k independent sets of **any** matroid N on the labels.
Select a cheapest maximum-size feasible subset. The private seats
can change which labels should compete in N, so choosing a winner
per pair first can fail. For example only the cheaper member might
be eligible for a shared place.

For every fixed η > 0, k ≥ L^(1+η) suffices for exact expected linear
comparisons on every weight order, where H = 1 + log* n and
L = ⌈H log₂(2H)⌉. The private seats can be arbitrary matroids on
disjoint bounded-size groups. Structural work is free.

The key is a sharper bound on the error of a sampled solution.
A price vector that justified the true answer can become badly
unbalanced in the sample. We can **choose a new vector after seeing
the sample**. It only needs to agree on a chain, leaving room to
move demand between coordinates of each layer.

## Model and result

Use the [block presentation](BLOCK_PILOT.md#result)

    r(X) = min_z g(z) + Σ_B F_B(X ∩ B,z).

Here g is a normalised monotone integer submodular function on
hidden coordinates. Each F_B is jointly integer submodular, zero
at empty visible input for every z, and has visible increments
zero or one. Blocks partition the labels and have size at most
a fixed s. In particular F_B is nonincreasing in z by diminishing
returns from empty visible input.

Restrict hidden coordinates to the greatest minimiser at full
visible input. Greatest minimisers are nested by uncrossing, so
all ranks are preserved. Let b be the longest sequence of hidden
coordinates strictly increasing g at each step within this domain.
With P = L ⌈log₂(2L)⌉ the expected comparison cost for integer d ≥ 8 is

    O_s(n + b P d⁶ 4^⌈log_{d/4} L⌉)
      = O_s(n + b L 2^O(√log₂(2L)))  for d = 4 · 2^⌈√log₂(2L)⌉.

This replaces the number of hidden bits in [threshold prediction](PILOT_THRESHOLD.md)
by the [number of capacity increases](PILOT_BREADTH.md), with a
different polynomial in d. No restriction on the number of bits
or incidences is needed.

For the example let z be a set of labels, g(z) = k rank_N(z),
and F_B(Y,z) = |Y − z| + rank_B(Y ∩ z) for the private matroid.
This is jointly submodular since it is |Y| minus the supermodular
nondecreasing nullity on Y ∩ z (use that intersection distributes
over meets and the join can only add elements). Minimisation allows
z ⊆ X by monotonicity of g. The matroid union formula gives exactly
the desired rank. At the full minimiser g is at most the answer
size r, so b ≤ r/k. This also works for a sum of shared rank
functions each with multiplicity at least k.

## The deterministic error bound

Fix an order. Let G be the true greedy winners, and take nonnegative
rational modular demands u_B on hidden coordinates as in the
[block support proof](BLOCK_PILOT.md#1-a-lower-support-that-works-at-every-prefix).
Write u = Σ u_B. We have

    u ≤ g,     F_B(Y,z) ≥ |G ∩ Y| − u_B(z),     u_B(full) ≤ |B|.

At every prefix paired with its greatest minimiser all these
function inequalities are equalities. In particular u(full) =
g(full) by the domain restriction. The distinct greatest minimisers
give a chain from empty to full, prepending empty if necessary.

Take arbitrary nonnegative integer block multipliers a_B. Let
w = Σ a_B u_B and solve the sampled problem with g unchanged and
each F_B multiplied by a_B. Compare the greedy increments to
a_B times the true winner bit on each label in B.

For each successive pair T ⊆ U on the chain, on D = U − T put
h(A) = g(T ∪ A) − g(T). Define

    Z = Σ_layers max_{A ⊆ D} (w(A) − h(A)).

**The sum of absolute count errors is at most**

    2Z + g(full) − w(full).                                   (1)

To prove it, in each layer grow a nonnegative modular y below
both w and h until no coordinate can increase. Clear denominators
first. Every coordinate where y is below w belongs to an h-tight
set, since otherwise one more unit would fit. Their union K stays
tight by submodularity. Hence w(D) − y(D) = w(K) − h(K), the
maximum overload since w − y is nonnegative and y ≤ h.
Now drop the w ceiling and increase y to a base p of h by the
same argument. Thus the distance from w to p on D is at most

    w(D) − y(D) + h(D) − y(D).

Indeed it is the least possible distance to a base, since on K
any base must drop at least the overload, and total mass is fixed.
Concatenate these bases. Then p ≤ g by diminishing returns, summing
the layer bounds on any test set. On every chain member p = g.
The total distance is the right side of (1).

Add the modular correction w(z) − p(z) to the sampled objective.
The corrected minimum on each prefix is exactly the desired scaled
winner count. The support inequalities give the lower bound,
and the original greatest minimiser attains it by chain equality.
[Projected variation](PROJECTED_VARIATION.md#1-a-contraction-theorem)
bounds the effect of removing this correction by its coefficient
distance in both directions combined. This proves (1).
The prices and chain are only analysis devices.

## Expected error without a charge for every coordinate

Independently let a_B equal q with probability 1/q and zero otherwise.
Then E w = u, so the last two terms in (1) cancel in expectation.
On each layer u(A) ≤ h(A) by tightness at T. Close A under h
inside D, preserving h and only increasing w. Hence

    Z ≤ max_K Σ_B (a_B − 1) u_B(K),

where K ranges over unions of one closed set per layer. On m
coordinates this family has at most Σ_{j≤b} binom(m,j) traces by
the [generator argument](PILOT_BREADTH.md#one-sample-with-the-true-layers-hidden).

For clarity, fractional block demands need no union bound over
their supports. Independently pick one coordinate per block with
probabilities u_B(i)/s, using a null symbol for the leftover mass.
Replace u_B(K) by s times the indicator of hitting K. Conditional
on the sample this can only increase the expected maximum by
convexity. Freeze these picks. Duplicate coordinates and nulls
cannot increase the trace count on any m blocks.

For v live labels and at most v blocks, the [independent second
sample calculation](PILOT_BREADTH.md#expected-discrepancy) now gives

    E Z ≤ 2s √(q v b (1 + ln(1+2v/(qb)))).

At b = 0 there is no shared cost and blocks solve independently.
Otherwise the forced threshold rule gives at most 4 E Z expected
wrong bits, by independence of the forced block's coin and (1).

## Minors and cost

Use the original restricted domain throughout. As in
[threshold prediction](PILOT_THRESHOLD.md#2-sample-whole-blocks-once),
keep contracted labels in live blocks as dummies ordered first,
delete other absent labels, and absorb blocks with no live labels
into g at their contracted input. There are at most v active
blocks including at most sv labels. For the absorbed cost g₀ use

    g₁(z) = min_{y ⊇ z} g₀(y) − min_y g₀(y).

This is normalised monotone integer submodular by uncrossing.
It preserves all projected ranks up to the normalisation constant
because every remaining F_B is nonincreasing in the hidden input.
A strict gain at x over z for g₁ forces a strict gain for g₀ over
a minimising y ⊇ z, by testing y ∪ {x}. All absorbed terms are
nonincreasing, so g increases there too, hence also over z.
Thus the original b still bounds every sequence. Restrict again
to the greatest minimiser for the augmented full input **before**
sampling. The bound counts errors even on the dummies.

Use q = max(1,min(P, floor(v/(b (C_s d)⁶)))) for a sufficiently
large constant C_s. As in [the breadth recursion](PILOT_BREADTH.md#recursion)
this buys expected error at most v/d². The [block threshold
algorithm](PILOT_THRESHOLD.md) costs expected O_s(v + vP/q)
including the sampled solve and external tests. Repair and recurse
as there. The bound follows by summing over the four children per
node to depth ⌈log_{d/4} L⌉. In particular we need no oracle for
optimising the shared matroid N.

## Checks and limitation

[Lean](../../LinearMatroid/FaceRepair.lean) proves the clipping and
base extension theorem on one layer, including attainment of the
maximum overload. [Projected variation](../../LinearMatroid/ProjectedVariation.lean)
and [generator extraction](../../LinearMatroid/PilotBreadth.lean)
have separate Lean proofs. The assembly, expectation and cost
are written arguments. The [checker](../../scripts/check_face_repair.py)
tests (1) for private quotas and shared eligibility with random
coverage costs over every block subset at three multipliers.

For arbitrary rank g with unit loads, one sampled coordinate can
already overload its singleton by q−1. Moving demand within a layer
cannot fix that. A general proof still needs a cheap way to expose
or approximate a suitable shared structure, or another error bound.
