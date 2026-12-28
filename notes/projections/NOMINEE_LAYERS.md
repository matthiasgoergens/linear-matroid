# Removing hidden replacement pairs in arbitrary depth

[Repricing hidden labels](RESERVATION_PATHS.md) gives an exact path
test for a different batch rule allowing shared replacements and
whole uniform selections.

Suppose we minimise in a known matroid with a strict weight order.
In the unknown optimal basis let each winner nominate its cheapest
possible replacement outside the basis. Choose any winners whose
nominees are distinct. Give the algorithm **just the union** S of
the chosen winners and their nominees.

We can remove S, solve the exterior once and recover all the hidden
pairs in expected O(|S|) comparisons. The pairs can straddle the
whole order. The nominee need not prefer its nominator in return.
And we can repeat this reduction to arbitrary depth with **only two
copies per surviving label in total**.

This generalises [adjacent pivotal pairs](HALF_ELIMINATION.md).
In particular, an adjacent pivotal pair qualifies because every
replacement is more expensive than the winner. For a different
example take a direct sum of two-element rank-one problems with all
winners cheaper than all losers. Every pair qualifies even if no
mates are adjacent. The argument also applies when the exchange
graph has many edges between pairs.

## What the algorithm needs

Make the [two-copy union](HALF_ELIMINATION.md#one-solve-on-the-exterior)
once. An independent set of occurrences can be coloured with two
colours so that each colour takes at most one occurrence per label
and projects to an independent set. Order clones consecutively, first
before second. The greedy basis F takes both copies of every original
winner and no others, since every full label prefix has twice its
original rank. A swap of one occurrence from a full label to an empty
label is possible exactly for an original basis exchange, by colouring
the resulting basis. No partition of the input into two bases is needed.

Maintain a minor K with symmetric twins and an all-or-nothing greedy
basis F. At a layer choose pairs (aᵢ,bᵢ) with distinct endpoints.
Both copies of aᵢ win. Label bᵢ is the cheapest losing label that
can replace one copy of aᵢ in F. This condition refers to K at
this layer. The algorithm receives only the set S of endpoints.

* Contract one public copy of every label of S and delete its other
  copy. Recurse on the remaining labels in this minor.
* Fix the returned exterior decisions in K by contracting winners
  and deleting losers. In the resulting local matroid L, one copy
  of every label in S forms a basis H.
* For each i in S, consider the donors j in S for which H can give
  up j's copy and take i's second copy. Include i itself by convention.
  Find the **heaviest** donor for every i. A self answer means i loses.
  Every other answer means i wins and gives its paired loser.

Only the last step uses weight comparisons. These are |S| set maxima
on |S| keys, with expected linear cost by the
[shared extrema bound](../../THEORY.md#verification-and-sampling).
Sets can be constructed by free independence tests. The dual operation
is allowed at any layer if its direction is specified. Complementing
the fixed copy just renames twins.

## Why the exterior survives

First delete the second copies of all endpoints, without contracting
anything. Every surviving original winner still wins by restriction.
For each pair consider the hyperplane spanned by F minus the deleted
copy of aᵢ. It excludes the first copy of bᵢ. It contains every
remaining predecessor of that copy, since any cheaper outsider
escaping it would be a cheaper replacement. Thus the first copies
of all bᵢ win as well. Distinctness matters here. This fills the
old rank, giving a basis consisting of the old exterior winners and H.

Moving H to the front keeps the answer. All of H is independent,
and an exterior occurrence that wins with these extra predecessors
already won before the move. The counts agree by rank. This proves
the invariant for the child, including the absence of split labels.
It works for every subcollection of the pairs.

## Why the decoder knows the partners

Number the hidden pairs by increasing weight of bᵢ. In L the two
copies of each aᵢ together form a basis. The first k pairs have
rank exactly 2k. Indeed both copies of each bᵢ with i ≤ k are
spanned by the corresponding prefix of winning labels. Otherwise
their fundamental circuit would allow some later aⱼ to nominate
a replacement cheaper than bⱼ. Exchanges in this local basis are
exactly the swaps in F with exterior decisions fixed.

H therefore saturates every such prefix. A transfer into pair i
can only come from a pair numbered at most i. Every eligible donor
weighs at most as much as bᵢ, since aⱼ is cheaper than bⱼ for
every j. And bᵢ itself is eligible for aᵢ. Apply the exterior
argument to all the pairs except pair i, leaving its two winning
copies in place. This gives exactly the transferred basis. For bᵢ
the self option suffices. Hence both endpoints report bᵢ.

At the outermost layer one can even recover the pairing for free.
Fix the exterior in the **original** matroid. On the remaining
labels write r for its local rank. Every subset T has 2r(T) ≥ |T|
by colouring H into two bases with the same fixed exterior. Each
prefix of pairs has equality by the fundamental circuit argument.
Equality sets are closed under intersection by submodularity. Thus
any equality set intersects each prefix in an even number of labels,
so it contains both or neither of each pair. The prefixes distinguish
different pairs. Enumerating all equality sets therefore recovers
the pairs, costing just one comparison each to orient. Deeper minors
can have odd rank on a group of full labels, so the general decoder
uses maxima.

## What this buys and what remains

Every order admits a complete schedule. As long as the current
matroid has more than one basis, some winning copy has a replacement
by basis exchange. Remove at least one pair. A unique basis is
recognisable without comparisons. There is no requirement that
successive pairs were already nominations in the initial problem.

Given the successive unordered endpoint sets, the expected bill is
O(n) even for linearly many layers. More generally one may stop
with m labels and add the cost of solving that core on at most 2m
occurrences. One can always check the reconstructed original basis
by [verification](../../THEORY.md#verification-and-sampling) and
fall back to sorting if a structural check or verification fails.
No test of the hidden layer conditions is required.

**Finding the sets remains open.** Even a complete valid schedule
can contain gratuitous sorting information. In a uniform half-rank
matroid each layer can remove just one pair, since every winner
nominates the same cheapest loser. After reservation the minor is
again uniform. For primal layers the schedule plus one comparison per pair lists all
losers in sorted order. With a fixed known winning half, even the
unordered layer sets reveal that order. Allowing dual layers
does not evade this. Each dual step removes the most expensive remaining
winner and an arbitrary loser. For a fixed schedule with a fixed
winning half, each primal step fixes the minimum of the remaining
losers and each dual step fixes the maximum of the remaining winners.
Under independent uniform permutations within the halves, conditional
on these tests for the preceding fixed steps, both remaining orders
are uniform. Thus the schedule fits only a 1/(n/2)! fraction of
orders. Even randomised exact schedule construction takes Ω(n log n)
expected comparisons on some input by the leaf probability bound. A useful general
algorithm must also allow other steps, such as selection, or refrain
from revealing the layers.

## Checks

[Lean](../../LinearMatroid/NomineeLayers.lean) proves the hyperplane
test, exterior preservation given the deletion winners and counts,
a span lemma, the tight capacity implication and the maximum decoder
given its cut and mate conditions. The construction of those cuts
and mates from nominations and the recursive comparison bound are
paper arguments.

[Exhaustive test](../../scripts/check_nominee_layers.py) enumerates
all 1,395 labelled rank-three binary matroids on six labels, taking label order as weight order. It checks all
distinct nominee batches and reachable residual count families,
including all choices among competing nominators. There were 1,540
distinct states and 5,218 batches, including 3,790 with a nonadjacent
pair and 1,737 with multiple pairs.
