# A laminar tree alone cannot choose a good interleaving

**Update.** [True rank quotas](RANK_CUBE.md) also admit a menu
obstruction, with a public partition into two bases.

The [depth-first obstruction](DEPTH_FIRST.md) is easy to avoid on its
own. Flatten the tree and permute the vertex groups. Can we choose
some distribution on **all** legal orders that always exposes a
constant fraction of the worst prediction error?

**No, even for laminar prerequisites, with two disjoint bases and
linear worst error.** The matroid must be allowed to influence the
distribution if we want such a universal guarantee.

## Quantifiers

The public input is a set B of sources, equally many targets, and a
laminar family of source sets. Each target must follow every source
of its assigned set. For a matroid M and legal order P let X(M,P)
count greedy target winners and b(M) be the maximum over legal P.

For any ε > 0 there are arbitrarily large public inputs on n labels
with the following property. Give any menu of s distributions on
legal orders, s at most c(ε) log log n. There exists a transversal
matroid M with B and its complement both bases, such that

    b(M) ≥ n/16,     max over the menu of E_P X(M,P) ≤ ε b(M).

The menu may include deterministic orders. Even choosing the best
entry after seeing M fails. The same bound holds in expectation for
a random menu chosen independently of M, for some fixed M.

This is a limit on estimating [joint promotions](TREE_PEEL.md).
**It is not a lower bound on matroid optimisation.** The unweighted
matroid is available for free in our main problem. The laminar
prerequisites here are given comparisons. We do not require that
they arise from the rank quotas of a laminar relaxation.

## The public instance

Take even h ≥ 2, q=h/2, and L positive. Use a complete binary tree
of height H = 8h (2h)^(L−1). Each of H layers j = 0,…,H−1 has
W = q 2^H sources, q at every leaf, and W targets, q 2^(H−j)
at every depth-j node. Thus n = 2HW. A target requires **all**
sources of **all layers** below its node. Labels are distinct.

We give one distribution on M against every fixed P. Choose t
uniformly from 1, 2h, …, (2h)^(L−1), meaning the L geometric
spacings. Set p = 2ht. Choose a uniform phase modulo p. Take every
full window [a,a+p) of layers starting at this phase, keeping only
windows within [0,H). In each window activate the second half
a+ht ≤ j < a+p. At least H/4 layers are active since at most 2p
layers are lost at the ends. For each inactive layer pair each
target with a distinct source of its layer below it, making them
parallel. Every such target always loses.

## Packing the cubes

In a window distinguish the h splits at depths

    i = a + kt,     k = 0,…,h−1.

The split at depth i uses the next bit of the leaf address.
In each active layer j partition leaves into cubes by fixing every
bit except these h bits. Apply a uniform random automorphism of
the rooted binary tree to this partition **and the addresses**.
Use the same automorphism for the whole construction. Equivalently
flip the two children independently at each node and remember the
original addresses.

Each leaf of a cube supplies q sources and q targets at its depth-j
ancestor, using a public bijection of the targets there to descendant
leaves and copy indices. Use the [hypercube slot matroid](DEPTH_FIRST.md#even-choosing-every-orientation-optimally-can-fail)
on those labels. At each vertex all h labels can take any incident
cube edge. Take a direct sum across cubes and layers. Both colours
separately are bases by orienting each cube along an Euler tour.

One legal benchmark order attains W/2 target wins on **every** active
layer. In original addresses, inside each depth-a subtree visit all
leaves of even distinguished parity before all odd ones. This can be
done simultaneously by lexicographic traversal of successive windows,
ordering the p-bit chunks by parity first, then by their bits.
Process all sources at a leaf together, inserting targets as soon
as their last prerequisite arrives. Every active target node lies
wholly in one parity class of its window. Thus in every cube all
even vertices finish before any odd vertex starts. Within the even
class the incident slot sets are disjoint, so all its targets win.
No order does better since at a vertex with a target win all q
sources must have won. Hence b is W/2 times the active layer count.

## Comparing an arbitrary order to a depth-first order

Fix P before drawing M. For a leaf u let C(u,d) be the position in
P of the last source below its depth-d ancestor. This is nonincreasing
in d. In each embedded cube construct a depth-first scan. At a split
of depth i, each half of the cube lies under one depth-(i+t) node,
since intervening bits were fixed. Visit the half with earlier
completion C(·,i+t) first. At vertices take sources before targets.
These are auxiliary scans within direct summands. They need not
respect prerequisites outside the summand.

By the cube calculation the combined depth-first target score is

    ρ b,        ρ = binom(h,h/2) / 2^h.

Use the [inversion matching](../exchanges/INVERSION_MATCH.md) between P and this
scan in each cube. The excess over the auxiliary score is at most
the number of matched pairs consisting of a target y winning only
in P and a source x winning only in the auxiliary scan. Such a
pair has y before x in P and x before y in the auxiliary scan.
They cannot be at the same vertex. Assign the pair to its split.

Let u be the leaf of y and v the leaf of x, and i their common
prefix length. The split visits v's side first. Consequently

    C(u,i+2ht) ≤ C(u,j) < pos(y) < pos(x) ≤ C(v,H) ≤ C(u,i+t).    (1)

Here and below clip depth arguments to H. The first inequality
uses j < a+2ht. The last uses the chosen orientation.

**Only one scale can contribute.** For a fixed pair u,v with common
prefix length i, the event

    C(u,i+2ht) < C(v,H) ≤ C(u,i+t)

can hold for at most one spacing t. The depth intervals for the
geometric spacings have disjoint interiors and the strict endpoint
removes ties. Write F(i,t) for the probability of this event on a
uniform ordered leaf pair with common prefix length i. Thus

    Σ_t F(i,t) ≤ 1.                                              (2)

This is where requiring sources across all layers matters. C is the
same clock for every possible hidden choice.

## Counting the excess

In a split at level k of a cube put m = q 2^(h−k−1), the number of
sources in each half, also the number of targets in each half.
If z matched pairs charge this split, at least z²/2 ordered
target-source pairs across it satisfy (1)'s endpoint event. Indeed
list the matched pairs by target position in P. Each target is before
every source at its own or a later index, and all pairs go from
the second half to the first in the auxiliary order.

Before choosing the automorphism there are 2m² possible directed
pairs across the split. Each ordered leaf pair maps uniformly to
ordered pairs of common prefix length i, by independent child flips.
Count both directions before inspecting the orientation. Hence

    E z² ≤ 4m² F(i,t).

No independence between the pairs is needed. At a fixed active j
and level k let Z(j,k) be the sum of z over all such splits. Their
2m values sum to W. By Cauchy–Schwarz, conditional on spacing and
phase,

    E (Z(j,k)/W)² ≤ F(a+kt,t).

Take Z zero on inactive layers. For fixed t,k each possible i
determines at most one window start a=i−kt, present for only one
phase out of 2ht. It contributes ht active layers. Averaging phases
and then spacings and applying (2) gives

    Σ_j E (Z(j,k)/W)² ≤ (1/(2L)) Σ_i Σ_t F(i,t) ≤ H/(2L).

Finally X ≤ ρ b + Σ_{j,k} Z(j,k), and b ≥ HW/8. A second application
of Cauchy–Schwarz gives

    E_M [(X/b − ρ)₊²] ≤ 32 h²/L.                               (3)

The positive part is important because different matroids can favour
different menu entries. Jensen gives (3) for each distribution's
mean score. Bound the squared maximum of the positive parts by their
sum. The resulting mean best ratio is at most

    ρ + √(32 s h²/L).

Choose h large enough for ρ < ε/2, then s ≤ ε² L/(128h²).
For fixed h, L grows as Θ(log log n). Averaging proves the stated
quantifiers, including the random-menu version.

## Verification scope

[HiddenCube.lean](../../LinearMatroid/HiddenCube.lean) proves the charge
from a matched inversion, exclusivity across spacings, the quadratic
crossing count and phase uniqueness. Packing, the common benchmark
and the probabilistic argument are written proofs.
Run `python3 -B scripts/check_hidden_cube.py` for 240 local matching scans
with background sources, including parity orders that beat the
depth-first score. These check the crossing inequalities and the
score bound by an independent maximum matching. Three small packed instances
also check the simultaneous benchmark, including two successive
windows and nontrivial random tree automorphisms. They use reduced
heights and do not test the asymptotic menu bound.
