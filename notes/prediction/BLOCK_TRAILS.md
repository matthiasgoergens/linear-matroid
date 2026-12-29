# Counting disagreement paths with a moving price threshold

The [rank-one argument](FLAG_PATHS.md) extends to **arbitrary ordered
blocks**, including blocks with internal dependencies. One statistic
gives the exact minimum number of paths under the joining rule below.
It is independent of which inversion matching we use.

Let q be the true strict cheap-first order, with public tie breaks.
Let p stably group it into blocks 1,…,s. Write G and B for their
respective greedy bases. We only need B, obtainable by solving each
block after contracting earlier blocks and deleting later ones. We
never sort the blocks internally. All costs below are additional
weight comparisons after finding B.

Choose **nondecreasing** price thresholds t₁,…,tₛ. Let T consist of
the labels priced below their own block's threshold. Define

    W = max over such T of |G ∩ T| − |B ∩ T|.

Ordinary cheap prefixes are allowed. So are layout suffixes of whole
blocks. Thus W controls both the price-prefix deficits of B and the
layout boundary deficits of G. It may exceed both maxima.

* Exact optimisation costs expected O(n(1+W)) comparisons by
  [prefix repair](../repair/PREFIX_REPAIR.md), with no advice.
* For K ≥ max(1,W) and 0 < δ ≤ 1/2, deterministic prediction
  missing at most δr winners costs O(n + r log₂(2K/δ)).
  By [one-shot repair](FLAG_PATHS.md#exact-recovery-and-the-remaining-question)
  the exact expected bound is O(n + r log₂(2+W) + r log₂ L)
  without knowing W. Here L ≥ 2 bounds the general exact rate on
  minors. All bounds are trivial at rank zero.

The first assertion is immediate. The second uses both directions
of order at once.

## An exact minimax identity

Match the two differences bijectively by [inversions](FLAG_PATHS.md#why-mistakes-come-in-paths).
Each arrow a goes from bₐ in B − G to xₐ in G − B. It goes strictly
forward in block index i and strictly down in price w, since the
orders agree within blocks. Allow a to precede d when

    i(xₐ) ≤ i(b_d)    and    w(xₐ) ≥ w(b_d).

These inequalities define a strict partial order. A path is a chain
in this order. It can skip whole blocks between successive arrows.

**The minimum number of paths partitioning the arrows equals W.**
For any moving threshold T, membership of bₐ implies membership
of xₐ. Hence the objective counts exactly the arrows entering T.
They are an antichain, since once an arrow enters T every later
arrow starts in T.

Conversely, take any antichain. At block j include prices through
the largest target price in the antichain whose target block is at
most j, including nothing if no such target exists. This threshold
rises weakly. It includes every selected target. Including a selected
source would put the arrow contributing the threshold before the
source's arrow, impossible. Thus the largest antichain has size W.
Apply the finite Dilworth theorem.

Both sources and targets on a path have strictly increasing block
indices and strictly decreasing prices. Break ties inside a block
by arbitrary public ID for the layouts. Apply the [two cover
algorithm](FLAG_PATHS.md#sort-a-subset-of-the-reference-then-contract-the-rest)
to get the deterministic prediction bound. The paths themselves
are never supplied to that algorithm.

[Lean](../../LinearMatroid/BlockTrails.lean) proves the per-arrow
count, the antichain cut equivalence and the two projected covers.
For the covers it bypasses Dilworth entirely. On either projection
colour each arrow by the length of the longest increasing price
subsequence ending there with weakly increasing block indices,
minus one. Such a subsequence is an antichain. Tied colours therefore
give decreasing prices across blocks, with distinct keys ensuring
there is at most one per block. Summation, the joint path partition
via Dilworth and the algorithmic consequences are written proofs.

## Three different scales

Write Nᵢ for the contracted block minor, rᵢ for its rank, Gᵢ for the
true winners in that block. For a price prefix P, B takes exactly
rank_Nᵢ(P ∩ block i) labels there, since it solves Nᵢ. Consequently

    W ≤ Σᵢ max_P (|Gᵢ ∩ P| − rank_Nᵢ(P ∩ block i))
      ≤ Σᵢ (|Gᵢ| − rank_Nᵢ(Gᵢ))
      = Σᵢ (rᵢ − rank_Nᵢ(Gᵢ)).

The second inequality uses monotonicity of nullity. The last sum is
the minimum number of replacements taking G to any basis of the
direct sum of the slices, by extending local independent subsets.
For uniform blocks it is just the sum of positive count shortfalls.
With dependencies the counts alone fail. Take parallel pairs
(a,b) and (c,d), blocks (a),(b,c),(d), and true order b,d,a,c.
The block ranks are 1,1,0 and the counts are 0,1,1. To see the
failure even with a correctly counted middle block, its single true
winner b is a loop in that slice. Both b and d can enter the same
price prefix before a and c, giving W = 2 despite total count
shortfall one.

For m private parallel pairs in singleton layout b₁,x₁,…,bₘ,xₘ,
let xᵢ beat bᵢ. The last sum is m and every block-boundary deficit
is at most one. If the true order is xₘ,bₘ,…,x₁,b₁ then W = 1.
If it is x₁,b₁,…,xₘ,bₘ then W = m, even though both the price and
layout prefix deficits are at most one. In either example the
private pair structure makes optimisation easy. These distinguish
the parameters, without implying a comparison lower bound.

## Recovering hidden uniform blocks for free

Here is a strengthening of the zero-regret case of
[uniform flags](../layouts/UNIFORM_FLAGS.md). Suppose some unknown
flag has uniform slices on mᵢ labels of rank aᵢ with nondecreasing
rank fractions aᵢ/mᵢ. Put

    K = Σᵢ max(0, aᵢ − |Gᵢ|).

Then expected O(n(1+K)) comparisons suffice, improving the previous
exponential dependence. The logarithmic prediction and exact bounds
above also apply with max(1,K). We need neither the flag nor K for
the exact algorithms.

In fact **every** such flag has the same mixed blocks as unordered
sets. Pure rank-zero blocks can be united at the beginning and
full-rank blocks united at the end. To see this, for 0 < λ < 1
maximise λ|X| − r(X) over subsets X. For any such flag, if X meets
slice i in zᵢ labels, diminishing returns gives

    λ|X| − r(X) ≤ Σᵢ (λzᵢ − min(zᵢ,aᵢ))
                 ≤ Σᵢ max(0, λmᵢ − aᵢ).

The prefix of slices with fraction strictly below λ attains equality.
Each maximiser must include every lower-fraction slice, exclude
every higher-fraction one and take all or none of every equal one.
Indeed at an interior z both linear pieces of the maximum
max((λ−1)z, λz−aᵢ) are strictly below the better endpoint value.

The inclusion-minimal and maximal maximisers therefore recover
each tied group by taking their difference. Inside the group,
two labels belong to the same block exactly when no maximiser
separates them, since each successive flag prefix through that group
attains equality. The two extreme pure groups are recovered by
taking λ sufficiently near zero and one. Thus K is unchanged on
choosing any such flag by free structural search. Linear selection
in the recovered slices gives B. Apply the preceding bounds.
If no such flag exists, fall back to a general solver.

The same recovery argument works for mixed slices satisfying
rank(X) > aᵢ|X|/mᵢ for every nonempty proper local subset X.
Use the actual local rank instead of min(zᵢ,aᵢ). One still needs
a solver for those slices and the rank-loss bound instead of mere
counts. A single large strictly uniformly dense slice can leave
the original problem intact.

## What would help with the general problem?

The minimax identity allows discarding exceptional arrows. If after
discarding h arrows every threshold cuts at most k remaining arrows,
the remaining projections each have a k-list cover. For fixed k and
ε > 0 apply the chain join separately to both layouts as in the
[flag proof](FLAG_PATHS.md), omitting at most εn further labels in
total. Merge the two certified chains and force B outside, using
[hidden chain repair](../lower-bounds/HIDDEN_CHAIN.md#why-this-matters-for-matroids).
The resulting prediction has at most 4h + 2εn erroneous bits in
linear comparisons. There is no need to locate the exceptions.

Thus it would suffice to cheaply find blocks and B on every minor
such that a bounded number of paths covers all but n/256 arrows.
For ε = 1/256 the [singleton split game](SPLIT_GAME.md) then has
linear reward before costs. We do not have such a construction.
