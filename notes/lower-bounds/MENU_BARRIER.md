# How much information must choose the projections?

The [fixed projection lower bound](../interleavings/BRANCH_BARRIER.md) survives two
changes at once. We can let the weights influence the choice of
projections. We can also hide which projection won each label by
reporting unions of large groups.

**Theorem.** Fix budgets a and g in bits, possibly depending on n.
Put h = a + g + ceil(log₂ n). If h = o(n), there are binary matroids
of rank n/2 on even n labels for which the following task costs

    Ω(n log₂(n/h))

expected comparisons under a uniform random order. The task is to
obtain Ω(n) distinct certificates in expectation under these rules.

* An arbitrary a-bit string depending on the input selects a plan.
  We can even supply the string for free. There are at most 2ᵃ
  possible plans after fixing independent coins.
* Each plan specifies **any number of groups**. Each group contains
  at most 2ᵍ universally safe laminar projections of the matroid, or
  of its dual. Use the reverse order on the dual. Keep the two
  polarities in separate groups.
* Determine just the union of greedy winners in each group. Count
  distinct labels across all groups. Share comparison outcomes freely,
  including comparisons used to choose the plan.

In particular h ≤ n^(1−ε) for fixed ε > 0 still costs Ω(n log n).
For a sublinear first comparison phase, its outcome transcript can
choose the plan. The result also covers arbitrary interleaving if
the list of possible final plans fits the same budget. It does not
bound unrestricted adaptation or recovering only the final basis.

[A simultaneous separation](../interleavings/SPARSE_NOISE.md) gives examples for
the polynomial-gap regime with an unrestricted linear expected
comparison bound on every weight order.

## Why small exceptional sets matter

Use the [binary graph construction](../interleavings/BRANCH_BARRIER.md#a-sparse-binary-presentation)
with m = n/2 on each side. This time take d of order (n/h)^(1/4),
rounded up to a multiple of four. Thus d tends to infinity, perhaps
very slowly. Set

    w = floor(n/(131072d)),     k = ceil(n/d²),     p = ceil(n/√d).

For large n, 2k ≤ w. Require expansion to 3du/4 neighbours for every
u-set on either side with 1 ≤ u ≤ w. The same random matching proof
works. Its probability bound for each u is the uth power of

    (em/u) exp(3d/4) (3du/(4m))^(d/4).

For d > 4 this increases with u. Substituting m/(65536d) bounds
the base by O(d exp(−c d)) for an absolute c > 0. Summation on both
sides proves existence. Use Boolean incidence when matchings overlap.

## Supplying two disjoint bases

We can insist the two halves of the input are bases. Index both
sides by 1,…,m. After forming the incidence matrix, choose its
diagonal bits so that the matrix is nonsingular. To extend an
already nonsingular principal block by one row and column, a
kernel vector with new coordinate zero must be zero. With new
coordinate one, the old equations determine at most one vector
of old coordinates. At most one choice of the new diagonal bit
satisfies the new equation on this vector. Choose the other bit.

This changes at most one edge at each vertex. A set of u labels
can therefore lose at most u private neighbours, on either side.
The graph we actually use has degree at most d+1 and at least
du/2 − u ≥ du/3 private neighbours for u ≤ w. Use d+1 as the block
rank threshold throughout. The representation [I | A] now comes
with the two bases for free. The same adjustment in the original
[fixed-family proof](../interleavings/BRANCH_BARRIER.md) preserves its asymptotic
bounds.

## The common exceptional region

For a primal prefix P₀ of length p call it good if it hits a private
neighbour of every left set of size k through w. The failure
probability is at most

    Σ_{u=k}^w [ (em/u) exp(−pd/(3n)) ]^u = o(1)

since m/u ≤ d² and p d/n ≥ √d. We deliberately make no demand on
smaller sets. Apply the same argument to the reverse dual prefix.

A stopping set meets no fundamental circuit in exactly one label.
Arbitrary unions of stopping sets are stopping sets. Every right
label in a stopping set has a left neighbour there, and every private
neighbour of its left part belongs to it. Thus no stopping set
avoiding a good P₀ has between k and w left labels.

Let Z be the union of **all** stopping sets disjoint from P₀ with
fewer than k left labels. It too has fewer than k left labels. If
successively adding such sets first reached k, the union at that
step would have fewer than 2k left labels, in the forbidden interval.
Consequently |Z| ≤ (d+2)k = o(n). This one exceptional set is common
to every tree in every plan.

Recall the [block decomposition](../interleavings/BRANCH_BARRIER.md#how-a-small-circuit-passes-through-a-quota-tree).
Each projection, after dropping loops, splits at caps above d+1 into
blocks of local rank at most d+1. A global winner must win in its
block. The complement inside a block of any local flat is a stopping
set. Hence a block flat containing its part of P₀ but missing a
specified label x outside Z must miss **more than w labels**.

## A short window for each possible witness

Fix an ordered prefix P extending good P₀. For each possible plan
and unseen x outside Z, select one group that would certify x if x
came next, if such a group exists. Choose deterministically from P,
x and the plan. These are the active labels for that plan. Importantly,
we do this for **every** plan before looking at the continuation.

Put t = ceil(√(nh)). With high probability simultaneously at every
such prefix, if a chosen group actually reports its x, then x occurs
within the next t positions. To prove it, consider a single projection
in that group. If x wins later than t, the closure in its block of the
labels up to that window's end omits x. This flat contains the block
prefix and misses more than w labels. The block has at most (n+1)^(d+1)
flats, by specifying a basis padded to length d+1. For each candidate
flat containing the prefix in the block, a uniform continuation avoids
its complement for t steps with probability at most exp(−tw/n).
If fewer than t positions remain there is nothing to prove.

Union bound over these flats, group members, plans, x, positions and
both directions. Conditional on each fixed prefix the continuation
is uniform. We never condition on the plan actually selected. The
total failure probability in addition to bad initial prefixes is at
most

    2 n² 2^(a+g) (n+1)^(d+1) exp(−tw/n) = o(1).

Indeed tw/n = Ω(n^(1/4) h^(3/4)), which dominates h and d log n.
For the latter ratio use √(nh)/log n → ∞. The number of groups in a
plan does not enter. We used a single witness group per possible
next label and plan.

## Counting short transcripts

Freeze the advice and a proposed tuple Y of group reports. At each
prefix keep a list of the active labels actually reported in Y by
their chosen groups. Use empty lists before p, on a bad initial
prefix, or whenever the list exceeds t. With

    b = floor((n/h)^(1/4))

also empty the lists when fewer than bt labels remain. Every list
then contains at most a 1/b fraction of the possible next labels.
On the high probability event above, for the true plan and tuple
the size cutoff never removes a list. Every certified next label
is active and must be reported by its witness group, because its
selection when placed next depends only on the prefix. We lose
at most p + |Z| + bt = o(n) covered positions per direction.

For any fixed δ > 0, coverage at least δn therefore gives at least
j = floor(δn/3) hits in one direction. By [permutation counting](../../LinearMatroid/ThinPaths.lean),
for any L the probability of such coverage in at most L comparisons
is at most

    o(1) + 2^(a+L+n+1) / b^j.

The factor 2ᵃ allows even free advice. Take L = floor((δ/32)n log₂(n/h)).
Since log₂ b is asymptotic to (1/4) log₂(n/h), this probability tends
to zero. All estimates are uniform in the independent random coins.
Expected coverage at least 2δn gives coverage at least δn with
probability at least δ, proving the expected bound.

## Even when all prefix ranks stay close to half

For any fixed ε > 0 the same lower bound holds on a distribution
satisfying the [flat prefix promise](../pivots/FLAT_PREFIX.md). In this
variant the order is random **within** consecutive components.
Take a fixed number u ≥ 1/ε of equally sized hard examples in
direct sum. Use the total advice and grouping budgets in constructing
each example. The total size N is u times the component size n, so
h = o(n) and log(n/h) is asymptotic to log(N/h). Use independent
uniform orders in the components, concatenated in a known sequence.
Every completed component contributes zero to 2r(P) − |P|. The
current one contributes between zero and n ≤ εN by the two bases
and its size.

Fix the orders of the other components. A projection on the whole
ground set induces one on the current component by contracting the
earlier components and deleting the later ones, in the relevant
polarity. To see that it remains laminar, fix a greedy basis of
the earlier part in the projection. Subtract its counts from each
cap and restrict the sets to the component. Independence with these
residual caps means exactly independence together with the fixed
basis. Greedy selects the same component labels as in the global
projection. Since the actual component optimum is independent of
the other orders, this local projection is safe for every component
order. Here even global safety only on the concatenated orders
suffices. Group unions restrict by intersection.

A simulation on a single component answers all comparisons outside
it or across its boundary for free. It needs only comparisons
internal to the component. Apply the coverage tail bound conditional
on the other orders, then average. With u fixed a union bound over
components shows that covering a constant fraction of all labels
with too few comparisons still has probability o(1). This variant
does not claim a uniform order on the entire direct sum.

## Where the scale ends

Either budget alone can reach linear size and bypass the obstruction.
With n advice bits specify an optimal basis, then ask for the minima
of its fundamental cocircuits. Each answer is already determined.
Without advice, put all cocircuit minima in a single group of size
at most 2ⁿ. Its union is the optimum, computable in linear expectation
on uniform orders by [lazy median recursion](../entropy/ORDER_ENTROPY.md).
These examples concern the information available to choose the
plan or hide individual answers. Neither supplies a worst-order
linear algorithm.

[BinaryDiagonal.lean](../../LinearMatroid/BinaryDiagonal.lean) proves the
diagonal completion with a trivial-kernel specification over GF(2).
[StopUnion.lean](../../LinearMatroid/StopUnion.lean) proves closure of the
small exceptional family under union and the resulting common
flat-complement bound from the hitting hypothesis. The tree descent
and permutation count use the earlier Lean modules. The probabilistic
estimates, graph construction and translation to reports are written
proofs.
