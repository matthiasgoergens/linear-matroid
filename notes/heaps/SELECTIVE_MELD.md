# Let winners from one heap compete with losers from another

A heap holds its labels in two bags W and D. We minimise, so W
contains the current winners. We ask only for the final partition.
Ordinary meld unites corresponding bags. Here is a second binary
gate with a nonnegative integer parameter k.

* Pool the **left winners and right losers**.
* Keep the cheapest k from this pool as winners, or all if smaller.
* The right winners stay winners and the left losers stay losers.

The status of a label can change again higher in the tree. For
example take left winners of costs 2,8 and a left loser of cost 4,
right winners of costs 3,9 and right losers of costs 1,7. For k = 2
the new winners cost 1,2,3,9. This can occur with child matroids
having loops or coloops. Comparing all labels to a single threshold
would give a different answer.

**Theorem.** Arbitrarily nest the two melds, with arbitrary caps
and promotions, on a tree of disjoint input sets. Each leaf may
itself supply the winners of an arbitrary matroid with a solver
of rate A per label on all its minors. The answer is a matroid
basis and takes O((1+A)n) comparisons. A deterministic rate
remains deterministic, and an expected rate on every input gives
the same kind of bound. There is no assumption on height, and
nothing charges labels for how often they enter a pool.

In particular one may alternate direct sums, **matroid free
products**, truncations and their duals arbitrarily above such
leaves. This extends [one chain of factors](ANCHOR_CHAIN.md) and
[the two heaps with transfers](TWO_HEAPS.md).

## Prefix calculation

For a cheap prefix take X on the left and Y on the right. Write
l = r_L(X), r = r_R(Y). The number of winners in the prefix is

    r + min(k, l + |Y| − r) = min(l + |Y|, k + r).

Use the right hand side as the new rank for arbitrary X,Y. At
k = r_L(E_L) this is the free product formula. Taking an empty
right input gives an ordinary cap. Taking an empty left input
gives promotion of the cheapest k losers. Duality reverses the
two inputs and uses k' = r_L(E_L) + |E_R| − r_R(E_R) − k
on the duals, after clipping k to the pool size. Substitute the
complement in the formula and subtract the total rank from the
result plus the size of the requested set.

## A two-bit translation

Each edge has three possible requests for its subtree on a subset.

| State | Contribution |
| --- | --- |
| 0 | Number of labels present |
| 1 | Rank |
| 2 | Zero |

A leaf contributes the indicated function. Its increments on
adding a label are respectively one, the matroid increment and
zero, nonincreasing in state. Pin the root request to 1. Ordinary
meld copies its request to both children. For the new gate allow
exactly the following transitions.

| Parent | Left | Right | Cost |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| 1 | 1 | 0 | 0 |
| 1 | 2 | 1 | k |
| 2 | 2 | 2 | 0 |

Minimising implements the formula. Encode each state by its two
threshold bits [state ≥ 1], [state ≥ 2]. Write the parent bits as
p,q and child bits as u,v and x,y. Require

    q = y ≤ x = v ≤ p = u.

The cost k(v−q) is modular. Equalities, inequalities and pins
are implications or unary terms, so violations can be given
submodular penalties exceeding the entire range of the other
terms. One subtlety remains at a leaf. We
need a submodular local function even on the unused bit pair
0,1. The linear interpolation in p,q of the three valid costs
would give nullity there, which need not be submodular.

For 0,1 give the leaf cost r(X) + n_v, where n_v is its ground
size. On the three valid states use the exact indicated costs.
Both middle states have matroid increments, with the bottom
and top bounding them. At fixed X the only nontrivial bit square
requires 2r(X)+n_v ≥ |X|, which holds. Thus joint submodularity
holds on the full Boolean domain, and every fixed state only
needs a free, rank-zero or original matroid solve.

Apply [the large local table theorem](../structure/PORT_TREE.md) with at most
six incident bits per node. This both proves the rank axioms and
supplies the comparison bound. The prefix identity then identifies
each actual winner by consecutive differences.

[SelectiveMeld.lean](../../LinearMatroid/SelectiveMeld.lean) checks the
bit encoding, modular cost on valid states, prefix arithmetic and
dual identity. The translation and use of the tree theorem remain
written proofs.
