# Repair at progressively finer accuracy

[Interaction versus comparison rate](INTERACTION_RATE.md) weakens the sufficient denominator to a power just above one of log-star and gives a padding converse.

[Delaying packs and replaying exchanges](../structure/DELAY_PACKS.md) gives
deterministic O(n log₂(k+2)) comparisons when each layout edge
separates at most k pairs of any ordered paired minor. This includes
bounded split width and allows unbounded ordinary connectivity.

[Using the general solver at every scale](REPAIR_FRONTIER.md#a-slower-decay-of-interaction-suffices)
allows inverse powers of a double logarithm in the interaction bound.

A single prediction with a small constant fraction of errors is
useful when we can make a fresh one on every minor. Here the
partitions need only exist on **the original matroid**. They give
absolute error budgets that can be terrible as fractions of a small
recursive call. We can afford to spend more comparisons per remaining
label as we descend.

## An unweighted sufficient condition

Partition the n labels of M into blocks of size at most b. Measure
interaction by the maximum, over unions A of whole blocks, of

    λ(A) = r(A) + r(E − A) − r(E).

Let K(b) be the minimum of this maximum over partitions. We can
find an attaining partition by exhaustive unweighted search. The
partitions for different b need not be nested.

**Theorem.** Suppose for fixed C and a > 1 we have

    K(b) ≤ C n / (log₂ b)^a           for 2 ≤ b ≤ n.

On every weight order we can find an exact minimum basis in expected
O(n) comparisons. The constants can depend on C and a. There is no
minor-closure hypothesis and no weight distribution assumption.

For example it suffices, at each scale b, to be able to delete and
contract at most C n / (log₂ b)^a labels in any mixture to leave
components of size at most b. The labels need not be actual winners
or losers of the specified kinds. Use those components and the
removed singletons as blocks. Every block-union cut ends with zero
connectivity and each removal changes its connectivity by at most one.

More generally, for any fixed integer D ≥ 2, put b_j = 2^(D^j)
and let h be the first j with b_j ≥ n. For n ≥ 2 the expected bound is

    O(n + D² ∑_{0 ≤ j < h} (4D)^j K(b_j)).                    (1)

Choose D with D^(a−1) > 4 for the theorem. No search over a or C
is needed if they are unknown. For example time-share all integer
D ≥ 2 with fixed positive fractions of comparison slots, or minimise
the displayed bound over D up to n (the asymptotic claim only needs
a fixed D). The estimates use uniform constants for the filters.

## The algorithm

At depth j solve a minor on m labels. If j = h sort and scan greedily.
Otherwise restrict the root partition at b_j to these labels. Every
union of the resulting blocks is a restriction of some original
block union. Its connectivity is at most K(b_j). Indeed deleting
a label on one side drops the rank of that side by at least the
drop in full rank, by diminishing returns, and each drop is zero
or one. Contraction follows by duality.

Use [the local cut predictor](../cuts/LOCAL_CUT.md) in the current minor.
Sort just within each projected block, costing at most m D^j
comparisons by mergesort. To recall the prediction, choose a locally
maximal block-union cut R,T. In each block contract the opposite
side and ignore the other blocks on its side. The local winners
together contain at least rank minus λ(R) true winners. Choose the
primal or reversed dual direction in which the pools fit the target
size, pad and complement if appropriate. The cited argument gives
at most K(b_j) misses, hence at most 2K(b_j) wrong membership bits.

Perform one [shared square](SQUARE_REPAIR.md) with this prediction
and fresh row and outsider sample rates p = 1/(4D). Solve all four
live problems by this same algorithm at depth j+1, discarding the
old prediction. The four problems are minors, even after the
certified fixings at each corner. They can be defined from the true
corner solutions before running their solvers. This justifies using
conditional expectations despite the order of the calls. The square
is exact given exact child answers. Finite depth ensures termination
even when a child repeats its parent. Skip empty calls.

## General comparison account

More generally assume absolute expected error at most 2K_j in
membership bits per call at depth j and expected local comparison
cost O(m D^j), including the filters. No partition is needed for
this version. Let W_j be total expected input size at level j and
e_j total expected errors. The square size estimate gives

    W_0 = n,       e_j ≤ 2·4^j K_j,
    W_{j+1} ≤ 2p W_j + 2e_j/p.

With Z_j = D^j W_j this is

    2 Z_{j+1} ≤ Z_j + 32 D² (4D)^j K_j.

Sum over j < h. The left-over terminal term is helpful, giving

    ∑_{j=0}^h Z_j + Z_h ≤ 2n + 32 D² ∑_{j<h} (4D)^j K_j.

The terminal sort costs at most Z_h in expectation. This proves
(1) and allows entirely different predictors at the different
scales. In particular, a minor of size m is allowed prediction
error C n / D^(aj) with the original n in the numerator even if
the cost per label grows like D^j. No comparisons are charged for
choosing which minor or partition to use.

## Arbitrary couplings on a balanced tree

Consider an unweighted decomposition in which, at a node of size m,
removing at most c m^α labels by deletion or contraction gives a
direct sum of children of sizes at most ρm. Here 0 ≤ α < 1 and
0 < ρ < 1 are fixed. Stop at any fixed bounded size. There is
no restriction on how the removed labels interact with the children.

Stop this decomposition at size b, above the bounded base case.
All prescribed removals on larger nodes together are valid, since
minors distribute over direct sums. Their number is at most

    c n b^(α−1) / (1 − ρ^(1−α)).

Charge each node's labels c m^(α−1) apiece. On any label's path
these charges decrease at least geometrically going up from the
last node larger than b. This proves the claim. Bounded b can be
absorbed into C. Taking e.g. a = 2 proves linear expected comparisons.

In particular the [recursive packet obstruction](../packets/PACKET_TREE.md)
has a linear algorithm on **every order**, even if padding labels
appear in the middle, siblings interleave arbitrarily, and the
couplings are arbitrary extensions and coextensions with the same
removal property. Each internal packet costs four removals and its
children have size at most half. Nobody needs to supply the tree.
This conclusion concerns the recursive construction before the
optional additional linear-size outer padding.

Another sufficient decomposition uses binary splits A,B with
children given by ordinary restrictions and λ(A) ≤ c m^α at
each balanced split. For any cut U of the parent, subadditivity
on both sides gives

    λ_M(U) ≤ λ_{M|A}(U ∩ A) + λ_{M|B}(U ∩ B) + λ_M(A).

Telescope to the size-b frontier and use the same geometric charge.
The interaction within each terminal block is zero for a block-union
cut. This formulation does not require finding elements whose removal
disconnects the two sides.

## Limit and formal scope

This condition alone cannot cover all matroids. In a rank-n/2
uniform matroid, a union of blocks can get within b of half the
labels by accumulating blocks until reaching half. Thus K(b) ≥
n/2 − b although ordinary selection solves the instance. The general
comparison account allows other predictors in place of local cuts.

[Lean](../../LinearMatroid/ScaleRepair.lean) proves the deletion and
contraction inequalities from the rank axioms, the scaled level
inequality and its finite telescoping sum. It builds on the
[local](../../LinearMatroid/LocalCut.lean) and
[square](../../LinearMatroid/SquareRepair.lean) calculations. The
algorithmic composition, probability and tree estimates above
are written proofs. No linear RAM time bound is claimed.
