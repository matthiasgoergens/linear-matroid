# Certifying one block after arbitrary earlier decisions

[Choosing forecasts on nested samples](../batches/MENU_RETURN.md) recovers
every minimum-error option in each of many menus.

The [cut load algorithm](CUT_LOAD.md) uses one reference basis for
the whole tree. We can change the reference at **every node**, and
even use unrelated references for the primal and dual calculations.
The blocks need not form a tree. Earlier decisions need only be
correct in the original problem.

This also strengthens [combining overlapping predictions](../certificates/CAPPED_PIVOT.md).
The following procedure produces individual certificates and works
even if optimising an entire block would be too expensive.

## One pass

Use a strict cheap-first order on E, optimum G and rank r. Choose
a block U and any basis B. Write

    C = B − U,     I = B ∩ U,     Y = E − (U ∪ B).

Precompute one list L. Contract C and run greedy on I ∪ Y. Keep
just the winning members of Y. This is an ordinary basis correction
request with reference I and exactly |L| misses.

Some labels inside U have already been settled. Let W be certified
winners there and Z certified losers. Write R = U − (W ∪ Z).

1. Contract C ∪ W, even when this set is dependent.
2. Solve on R ∪ L, deleting everything else.
3. Certify all returned members of R as global winners.

**Guarantee.** Including W, at least |I| − |L| members of U are
now certified winners. The new solve involves just |R| + |L| labels.
We never compare all of U again merely because it sits in a larger
block. Only the original matroid and the comparisons in the local
solves are needed.

**Proof.** Imagine the solve in step 2 retained everything outside
the contraction. Every free winner wins globally because contraction
only enlarges the greedy predecessor set. Thus Z is irrelevant. Any
winning external label y lies in Y and also wins the original list
test. Indeed that test contracts only C and admits only I ∪ Y,
so every predecessor of y there is also a predecessor in the imagined
solve, possibly contracted. Consequently the reduced ground retains
the entire free optimum. Deleting all other competitors is safe.

The imagined solve returns r − r(C ∪ W) ≥ |I| − |W| free winners.
At most |L| are external. Add back W. This proof does not require
the earlier decisions to agree with B or with the optimum of the
projection using B. In particular W need not remain independent
after contracting C. ∎

## Both directions

Repeat in the reversed dual with any dual basis, using the original
losers as certified dual winners. Let m = |U|, b₊ and b₋ be the two
internal reference sizes and s₊ and s₋ the list lengths. The number
left undecided in U is at most

    g = m − b₊ − b₋ + s₊ + s₋.                              (1)

The right side is necessarily nonnegative. The two passes can start
from the same previous decisions or run successively. Complementary
references give g = s₊ + s₋. At E both lists are empty and g = 0.
A final pass there always completes exact optimisation.

For example in a rank-one uniform matroid let U contain two labels
and let the global minimum lie outside U. If the primal reference is
inside U, the list includes the global minimum. If we independently
choose the dual reference to contain all of U, its list is empty.
The two lower bounds add to two, so the gap vanishes despite a
nonempty list. Here we can choose the dual basis by omitting the
global minimum. This illustrates (1), without suggesting that finding
such a basis is free.

## The cost for an arbitrary schedule

Prepare all the requests first and make two joint list computations,
one per polarity. Let sᵢ = s₊ + s₋ and

    b(x) = 1 + log₂ log₂(2+x).

By [batch correction](../batches/BATCH_CORRECTION.md) the expected cost
is O(n + Σ sᵢ b(sᵢ)³). Use [the sharper local rate](../batches/LOCAL_CORE_BILL.md)
when useful. For adaptively ordered passes on these precomputed
requests let rᵢ count unresolved members immediately before block i.
With fresh coins the [general solver](../general/CHANNEL_RAMPS.md)
costs O((rᵢ+sᵢ)b(rᵢ+sᵢ)) in expectation. One can simply sort each
local problem instead if desired.

There is a public bound before doing any local solves. For each earlier
block Uⱼ at most gⱼ of its labels can still be unresolved. Thus rᵢ is
at most the largest size of A ⊆ Uᵢ with |A ∩ Uⱼ| ≤ gⱼ for every earlier
j. Optimise even the order of passes using this bound by free search.
Alternatively, for any fractional cover of Uᵢ by earlier blocks and
new singletons, charge weight times gap on each block and weight
times one on each singleton. Summing over the actual unresolved
members proves this bound. Neither argument needs disjointness.

For a binary partition tree with singleton leaves process children
first. Each internal node has rᵢ at most the sum of the two child gaps.
If b₊ + b₋ ≥ m everywhere, charge each local bill to the largest of
the two child loads and the current load, using one for a leaf.
Each load occurs at most twice. This proves the exact comparison bound

    O(n + Σ sᵢ b(sᵢ)³)                                       (2)

in expectation, even with different bases at every node. In
particular a balanced tree with sᵢ = O(m^α) for fixed α < 1 costs
expected linear comparisons. No assumption about the complexity
of the matroid inside a block is required.

## Verification

[FlexibleBlock.lean](../../LinearMatroid/FlexibleBlock.lean) proves
the reduction to R ∪ L and the soundness and count of the certified
winners from the rank interface. Its shortlist hypothesis is that
the supplied list contains the external winners of a test containing
all uncontracted exterior labels. It also checks the two-polarity
arithmetic for b₊ + b₋ ≥ m in contraction coordinates. The schedule
and comparison accounting are written proofs.

[The check](../../scripts/check_flexible_block.py) runs 7,680 ordered
binary examples and 100 Vámos examples. It visits all subsets in
shuffled order, choosing fresh bases in both polarities. It checks
the pruned solve against the unpruned contraction and tests both
counts. It uses direct scans in place of the batch primitives.

[Screening a menu](MENU_SCREEN.md) chooses the tree and the two
references per node from a large family using shared random samples.
