# Omitting a constant fraction of swaps can require sorting

[Two bases can be merged](PRICE_MERGE.md) in linear comparisons.
Even finding a merge which moves **some fixed fraction less than
the obvious one whenever no movement was necessary** can take
Ω(n log n) comparisons. This holds for one proposal, a public
one-unit shortfall, and a direct sum of parallel pairs.

Minimise in a strict order. We know two bases D and C and some
comparisons P. An answer E must be a basis satisfying

    E(I) ≥ max(D(I), C(I))

on every prefix I of the actual order, where E(I) counts members.
Its movement is |E−D|. Compare to the best movement on that order,
which the algorithm does not know. We measure comparisons made
after receiving P, and require correctness on every extension.

## A quantitative tradeoff

For every m ≥ 2 there are 4m labels and a fixed P with C(I) ≤ D(I)+1
on every ideal. One public answer of movement m always works.
There are m! orders on which D itself works. Under the uniform
distribution on just these orders any always correct algorithm
using K moves has expected comparison cost at least

    E log₂(m! / K!) ≥ (m − E K) log₂(m!) / m.                 (1)

Thus on these orders an expected linear comparison algorithm must
make m − O(m/log m) unnecessary moves on average. This includes
algorithms with additional private randomness. Any multiplicative
approximation to the optimal movement has to use zero moves there.
Even an additive allowance of (1−ε)m still forces sorting cost.

## Construction

Use m pairs (Xᵢ,Yᵢ) and m pairs (dⱼ,cⱼ), with one element of each
pair required. D chooses Y and d, C chooses X and c. Give away

    X₁ < Y₁ < X₂ < Y₂ < … < Xₘ < Yₘ,       dⱼ < cⱼ for every j.

The first chain can give C at most one extra member at a time.
Every other pair favours D. The optimum chooses X and d and needs
no new comparisons. It moves m.

For each permutation π concatenate the m blocks in increasing i,

    d_{π(i)}, Xᵢ, Yᵢ, c_{π(i)}.

Here D dominates C everywhere. Its lead within each block is 1,0,1,0.
The algorithm must still be correct away from this family. In
particular we have not promised that the input has this form.

## An omitted swap determines a partner

Fix a deterministic leaf reached on such an order. Its transcript
and P define a partial order Q. Every ideal can be a prefix on some
extension reaching the same leaf. Thus the modular function

    f(I) = E(I) − C(I)

is nonnegative on ideals. Its zero ideals are closed under intersection
and union, since f(I)+f(J) = f(I ∩ J)+f(I ∪ J).

On our order every whole-block boundary is tight, meaning f = 0,
since each basis has exactly two members per block. The requirement
to dominate D immediately after the first label in each block forces
E to keep all d's. Suppose E also keeps Yᵢ. From the tight prefix U
before block i to the tight prefix V just after Xᵢ, exactly two
labels arrive, d_{π(i)} with coefficient +1 and Xᵢ with coefficient −1.
Every tight ideal W contains both or neither. Indeed V ∩ W and
U ∩ W are tight, so their difference has total coefficient zero.

Apply this to the whole-block boundaries of **any other** permutation
σ reaching the leaf. The two labels have to be in the same σ-block.
Thus σ(i) = π(i). This recovers every unflipped position without
assuming that the algorithm explicitly reports any permutation.

With K flips there are at most K! permutations at the leaf. The
entropy of the leaf is at least log₂(m!) − E log₂(K!), a lower
bound on average binary depth. Fix the coins first and then average.
The second inequality in (1) follows since log₂(k!)/k is increasing
for k ≥ 1, with zero contribution at k = 0.

In particular, deciding just whether **D already dominates C** costs
Ω(n log n) comparisons. At any affirmative leaf use E = D above.
For the same reason, a certificate obtained by freezing both
endpoints outside a set S and guaranteeing that some merge is
available within it must pay the bound with the number of fully
released X,Y pairs in place of K. On a permutation order, the
strongest possible completion inside S simply takes X on every
fully released pair and keeps D elsewhere. This same completion
dominates any permitted choice on every extension of P.

## Sharpness on the hard distribution

To save h specified good pairs' worth of moves on these orders, take
the first h indices j of the d,c pairs. Locate each dⱼ in the public
chain by binary search. Check that dⱼ < Xᵢ < Yᵢ < cⱼ for the following
pair, with all selected i distinct. When this succeeds leave those i
unchanged and flip all other X,Y pairs. Whenever an omitted Xᵢ
would give C a lead, its assigned dⱼ offsets it. Otherwise use a
full solve, sorting if necessary to obtain a minimum movement answer.
On the displayed family the checks always succeed and cost O(h log m),
matching (1) up to constants. This last cost is distribution-specific.

## Consequence for the research programme

[Shared path compression](PATH_SHORTCUTS.md) optimises within a given
path representation. In this example the public chain gives one
augmenting path paying m steps and none of its internal shortcuts
work on the hard orders. To attain zero cost one would have to
use the other pairs. Even allowing unrestricted changes of path
cannot do this cheaply. The [walk bound](MERGE_WALK.md) therefore
has a useful feature. It pays for total movement without requiring
each step to know how much movement it could avoid.

[Lean](../../LinearMatroid/MergeBarrier.lean) proves closure of the
tight intersections and the two-label inseparability lemma from
the modular leaf inequalities. The construction and the entropy
argument are written proofs.

[Small-instance checks](../../scripts/check_merge_barrier.py) verify the separating ideals and the companion menu construction for m up to five.
