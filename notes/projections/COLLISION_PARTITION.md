# Merging collisions through hidden deletions

[Propagation of collisions](COLLISION_WAVE.md) bounds the cost of joint projections by repeated nominations and the spread to hidden groups by their total overlap per round.

Two rows can nominate the same winner because they need to be solved
together. But a single cheap outsider can also make *all* rows nominate
the same winner. How do we tell these cases apart?

We can afford to get this wrong on a few groups. Merge based on
predictions, keeping the original reference basis throughout. A bad
merge then changes the next queries only locally. In particular we
never contract a predicted winner.

## The bound

Fix a reference basis B of size q on n elements. Minimise with public
tie breaking. For analysis delete h unknown elements H outside B,
giving N. For J contained in B let F(J) be the greedy basis of

    N / (B − J),

excluding contracted labels. Think of releasing J from a commitment
to take B. Each answer has size |J|. If J ⊆ K then F(J) ⊆ F(K).
Indeed, a winner is outside the span of its cheaper predecessors
together with the contracted set. Shrinking that set preserves the
test. In particular every answer is contained in the clean optimum G.

Partition B into nonempty blocks A of size at most a fixed d ≥ 1. Put

    e = q − |⋃ F(A)|,
    J₀ = 1 + log* n,   L = ⌈J₀ log₂(2J₀)⌉,   P = ⌈L(1+log₂ L)⌉.

**Theorem.** Given only M, B, d and a comparison oracle, we can find
the exact original optimum in expected O_d(n + P(h+e)) comparisons.
The bound holds for the *best* hidden deletion and partition. In
particular h+e = O(n/P) gives linear comparisons. Structural work
can be exponential. The empty basis is immediate.

At d = 1 this is the [pooled threshold](../certificates/THRESHOLD_POOL.md)
application. Already d = 2 allows a linear number of repeated singleton
nominations.

## What exact merging discovers

Start with singleton parts of B. Read their F lists. Join parts whose
lists meet and merge each connected component. Repeat until there are
no overlaps. With exact answers and no size cap this gives the unique
finest partition with disjoint lists. Indeed each merge respects
*every* such partition by nesting, and every nontrivial round drops
the part count. A partition with disjoint lists covers G by counting.

Equivalently this finest partition is the common refinement target
for splitting the residual matroids on B after all price prefixes.
More precisely, a partition has disjoint lists iff for **every**
prefix X of the whole clean order, the rank function

    s(S) = r_N(X ∪ S) − r_N(X),   S ⊆ B

splits as a direct sum on its blocks. This includes basis labels in
X as loops. Indeed

    |F(A) ∩ X| = |A| − (s(B) − s(B − A)).

If the lists are disjoint they cover G, so the last marginal ranks
s(B) − s(B − A) sum to s(B). In any ordering of the blocks the
successive rank increments dominate these last marginals and telescope
to the same sum. Put each block first to get equality with s(A).
Additivity of block ranks gives the direct sum (the union of arbitrary
block bases spans and has full rank size). Conversely a direct sum
gives equality of prefix counts, hence of multiplicities by successive
differences. Compare [prefix blocks](PREFIX_BLOCKS.md) for two bases.
There is no uniformity condition inside a block.

## Noisy algorithm

Use d reads with a merge after all but the last. Each read applies
[pooled thresholds](../certificates/THRESHOLD_POOL.md) with fresh
coins, rank and load caps both d. One row per current part J asks
for M / (B − J), padding contracted labels as loops. Removing H
from that row gives exactly the desired clean problem. Replace any
predicted list longer than |J| by the empty list. Merge components of
the predicted overlap graph only when their total size is at most d.
Leave every part of an oversized component unchanged.

Use the union of the final predictions as a mask and run
[exact repair](../repair/SAMPLE_POTENTIAL.md) with the
[general solver](../general/FUTURE_TREES.md). No guessed answer
needs to pass a test before the next read.

### Why errors stay local

Call the hidden blocks parents. Permanently mark every parent sharing
an answer key with another parent. This marks at most 2de coordinates
of B since a key occurring m ≥ 2 times accounts for m−1 units of e.
Each unmarked parent is partitioned internally by current parts.
All remaining parts lie entirely in the marked coordinates.

Let D be the current number of marked coordinates. At most D rows
come from them. Outside those rows a clean key occurs at most d times
by nesting and disjoint parent answers. Conditional on the history,
the expected number r of wrong rows and expected read cost satisfy

    E[r | history] ≤ O_d(n/P + h + D),
    E[cost | history] ≤ O_d(n + P(h+D)).

Mark whole parents with any new prediction error, bringing the
marked count to at most D + dr. The rows now marked have at most
D + dr predicted keys in total. Each such key can touch at most
one still unmarked parent. Mark those neighbouring parents too.

There is no second wave. The neighbours had exact predictions,
disjoint from every other previously unmarked parent's predictions.
Thus every surviving parent has only internal components, all small
enough to merge. This restores the invariant with

    D_next ≤ (1+d)(D+dr).

Over d reads the expected marked mass stays O_d(e+h+n/P). This is
why d is fixed. The constants here grow rapidly.

Any parent surviving to the end experienced only exact internal
merges. While its lists overlap it loses at least one part per round.
Once disjoint they stay unchanged. Thus d−1 rounds suffice, and the
last read covers its entire parent answer by nesting and counting.
The surviving parents contribute q−D_final distinct members of G.
The mask has size at most q, so its distance from G is at most
2D_final. Restoring h deleted elements changes at most h basis slots
by greedy persistence. Repair costs expected O(n + P times the mask
distance) conditional on the mask. This proves the claim.

[Lean](../../LinearMatroid/CollisionPartition.lean) checks the exact
refinement invariant, the charge list bound, isolation along arbitrary
paths and the round bound. The matroid and expected cost arguments
here are written proofs.

## Two equivalent ways to tolerate damage

* Contracting the initially marked parents removes at most 2de
  coordinates and gives an exact split on the remaining reference.
  Their release queries are literally unchanged. Conversely, if
  contracting t reference coordinates suffices, add them back as
  singleton parents. The other lists already cover q−t distinct
  winners, so e ≤ t.
* Suppose an exact split exists after changing the prices of t
  arbitrary labels. Delete the changed outsiders and contract changed
  reference coordinates' parents. Also contract the parents whose
  modified answers contain a changed outsider. Each changed outsider
  hits at most one parent, so at most dt coordinates are contracted.
  Untouched queries have identical answers because deleting losers
  preserves greedy and changed reference labels are already contracted.
  Hence O_d(n+Pt) expected comparisons suffice on the actual order.

## A connected example

Over the binary field take reference pairs aᵢ,bᵢ forming a coordinate
basis, one outsider vᵢ = aᵢ+bᵢ per pair and z = Σ vᵢ. Put z first,
then all vᵢ, then the reference. The fundamental circuit of z contains
the entire reference, so the matroid is connected. Every nonempty
release nominates z. The exact uncensored partition has only one block.

Hide z. Each singleton pair of queries now nominates the same vᵢ
twice, while releasing each pair together gives vᵢ and its cheaper
reference member. Different pairs have disjoint lists. The bound
uses d = 2, h = 1, e = 0. With d = 1 at this reference one must
pay a deletion or a duplicate per pair even after removing z.

This separates the parameters at a fixed reference. It is not a
lower bound for other algorithms. In particular the clean case also
admits [prefix row](PREFIX_ROWS.md) methods. The useful feature here
is robustness to hidden deletions. Finding an inexpensive reference
with small damaged blocks on general inputs remains open.
