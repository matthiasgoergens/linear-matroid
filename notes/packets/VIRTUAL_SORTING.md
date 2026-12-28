# A sharp range obstruction for conditional membership

[Sharing the boundary](../boundaries/SHARED_BOUNDARY.md) forces Ω(N log N)
comparisons on N labels for a single bit about conditional regional
answers, even when ordinary optimisation takes linear comparisons.

Computing [conditional decisions](VIRTUAL_RANGE.md) exactly can cost
**Ω(m log₂ R)** comparisons inside a region of size m with winner-count
range R ≥ 2. This matches the range term of [adaptive
shields](../boundaries/ADAPTIVE_SHIELD.md). Even one bit can cost that much. The
matroid is a partition matroid, the region has **no** internal
possible exchanges, and each exterior label has just one prerequisite.

There are Θ(mR) labels in the full instance. This is a lower bound
for a proposed subroutine with a budget proportional to the region.
It gives no superlinear lower bound in the size of a matroid.

## Quotas as simultaneous order statistics

Take r ≥ 2 and b ≥ 1. Inside U put n = br keys and r targets
t₁ < ⋯ < tᵣ in known target order, so m = n+r. Give each key its
own free singleton. For each i make a group consisting of tᵢ and
one exterior copy cᵢⱼ for each key j. Its quota is ib. The only
other known comparisons are j before cᵢⱼ. The copies have their
own labels and can have arbitrary distinct prices subject to these
inequalities. No two labels of U share a group, so an adjacent
swap internal to U cannot change the optimum.

Condition on the relative order inside U. The early scan places all
copies immediately after their key, in public tie order. Therefore

    tᵢ loses early  iff  at least ib keys precede tᵢ.

This is precisely the test that tᵢ **can** lose in some compatible
completion. The late scan wins all targets. The unconditional range
R is exactly r, witnessed by taking all targets first or taking all
keys and copies first. Even for each fixed internal order the two
extreme answers can be read off just by counting keys.

Ask only whether **all targets can lose simultaneously**. On a hard
input put b keys before t₁, b more between t₁ and t₂, and so on.
Every permutation of the n keys gives a yes input. The tree must
also be correct on other orders. If outside comparisons are allowed,
place all copies after all of U in a fixed order on every input.
Such comparisons can be simulated for free. The conditional query
is always relative to the original transcript and the U order alone.

## Why every yes leaf reveals the ordered blocks

Close the leaf comparisons and the given U relations transitively.
Let Fᵢ be the keys forced before tᵢ. These sets are nested. There is
one extension putting **exactly** Fᵢ before each tᵢ among the keys.
Output F₁ then t₁, then F₂ − F₁ then t₂, and so on, ending with
the remaining keys. Use a topological order inside each difference.
A key predecessor of an emitted key is due no later by transitivity.
A required earlier target must already have been emitted since
otherwise it would have to precede itself or a previous target.

Thus at a yes leaf |Fᵢ| ≥ ib. On a hard input there are exactly ib
predecessor keys, so the leaf determines every block as a set.
It covers at most (b!)^r hard permutations. Uniform hard inputs
therefore require average depth at least

    log₂(n! / (b!)^r) = Ω(n log₂ r).

For example, restrict to b rows of r distinct keys each and allow
one key from each row per block. There are (r!)^b equally likely
ordered block assignments, giving the same asymptotic bound directly.
Fixing coins then averaging gives the worst-input expected lower
bound for always-correct randomised trees. Conversely multiselection
of the r block boundaries by recursive median splits costs O(n log r).
Compare each target with the maximum of the corresponding block.
So the test itself has tight complexity.

## Even partial or approximate target answers

Suppose the algorithm must settle at least αr target bits correctly
without mistakes on the hard inputs, for fixed α > 0. It must never
make a false assertion on any input. At each such leaf, every
settled bit needs |Fᵢ| = ib. Take the b-row distribution. In each
row, knowing s of these prefixes gives s+1 ordered groups whose
sizes sum to r, with only the last size possibly zero. The product
of their factorials is at most (r−s+1)!, by concentrating all
surplus in one group (moving a unit from a smaller group above
its minimum to a larger one increases the product). Equivalently
use a! d! ≤ (a+d−1)! for positive a,d, ignoring a final zero.
Thus the leaf probability is at most

    ((r−s+1)! / r!)^b,    s ≥ αr.

This still costs Ω_α(n log r) for growing r. The set of targets may
be chosen adaptively. The requirement concerns targets specifically.
The free singleton keys would make it trivial to report many U bits.

Even a full prediction with at most εr wrong target bits on **every**
input for fixed ε < 1/2 has this lower bound. At a hard leaf compare
the all-loss vector to the vector on the simultaneous minimal
extension above. Both must be within εr of the same prediction.
Hence at least (1−2ε)r prefixes are forced exactly. This argument
requires a pointwise error guarantee, not merely a small mean error
over a prior.

## What parameter is missing?

The example has nr boundary incidences from targets to copies.
For a general region let d count all exchange edges with at least
one endpoint in U. There is a complementary expected upper bound

    O(m log₂(2+d/m))

for both endpoints. Request the last U predecessor for every
incident exterior vertex in one [set maxima](../../THEORY.md#verification-and-sampling)
batch. Empty sets need no comparison. An exterior neighbour precedes
a target early iff its anchor is strictly earlier than the target
(or is the bottom sentinel). Together with the internal edges these
are at most d requested comparisons on m keys. The graph is fixed
after the maxima reports. Its acyclic orientations are determined by
indegrees (any two differing orientations with equal indegrees
would yield a directed cycle on the differences). Thus their number
is at most (1+2d/m)^m by the arithmetic-geometric mean inequality.
Use [graph learning](../entropy/STAR_ENTROPY.md) with a uniform prior on those
orientations and fresh coins, then [incident-edge
sufficiency](../exchanges/SWAP_COMPONENTS.md#exact-final-round). Reverse for late.
This also matches the lower bound here since d = nr. Every copy
can exchange with its target by taking all keys first, all earlier
targets, and ib−1 other copies from that group before the pair.

Consequently an argument charging only for internal components and
the number of different anchor **keys** misses the cost of reusing
the same keys at many distinct quotas. Local nesting still handles
large d. In this family even the singleton prerequisite sets of one
target are mutually incomparable.

## Formal scope

[VirtualSorting.lean](../../LinearMatroid/VirtualSorting.lean) proves the
b = 1 threshold computation on the hard inputs and the single-target
perturbations, and the factorial depth bound for the one-bit test
on just those inputs. With b = 1, moving tᵢ left across its immediate
key changes the answer while changing only that comparison. Two
permutations reaching the same leaf must therefore put each key no
later than its position in the other. The partition matroid reduction,
general b, approximate extension, expected bounds and matching upper
bounds above are written proofs.
