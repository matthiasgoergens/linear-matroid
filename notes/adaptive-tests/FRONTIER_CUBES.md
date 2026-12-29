# Many independent competitions survive a bounded number of batches

[Frontier repair](../boundaries/FRONTIER_REPAIR.md) solves the problem
in expected linear comparisons if one preparation leaves bounded K.
Here K is the largest direct sum of parallel pairs that can occur
on labels simultaneously available after one ideal of the transcript.
Even a **single** preparation of this kind needs unbounded adaptivity.

[With unrestricted adaptation](../entropy/CUBE_DICTIONARY.md),
one exact randomised solver per matroid uses O(n) comparisons
on average on these distributions, even with hidden adaptive
guard counts. The lower bound depends on limiting rounds.

Allow batches of [unordered selections](../lower-bounds/SELECTION_BARRIER.md).
One query returns the k cheapest or dearest occurrences of any
specified multiset, at cost k. Ties within a label are public.
Only reports are available. The transcript P contains the implied
comparisons between distinct selected and unselected labels, with
transitive closure. Ordinary comparisons and set extrema cost one.

**Theorem.** On binary matroids supplied as two disjoint bases,
n = 2^(d+1), fix R ≥ 1. Write lᵢ for the i-fold binary log of n.
For 1 ≤ C ≤ c_R l_R, with c_R a sufficiently small constant, any
R rounds costing at most Cn in expectation on each order leave,
on some order with constant probability, simultaneously

    A ≥ Ω(n),
    K ≥ Ω(n/C)                            if R = 1,
    K ≥ Ω_R(l_{R−1}/(C² l_R))             if R ≥ 2.

Here A is the [disjoint sensitive swap count](../boundaries/SWAP_PIVOTS.md).
Thus bounded expected log(2+K) requires Ω_R(n l_R) total expected
quota. With a linear budget it requires at least log* n − O(1)
rounds in the worst case. These are bounds on preparation, even
without any request to predict or identify winners.

In particular, one linear batch can leave a **linear** K. Having
many unresolved consecutive swaps alone would not prove this.
Their witnesses might need incompatible prefixes. We use random
times to put many witnesses at the same prefix.

## A cube with a hidden matching

For every S ⊆ [d] use two binary columns

    a_S = e_S,     b_S = e_S + ∑_{i ∈ S} e_{S−i}.

These are two bases by triangularity. Unlike the
[guarded cubes](GUARDED_CUBES.md), use just immediate predecessors.
Each index S always has a_S before b_S.

For R−1 levels use the guarded cube construction with dimensions
d = d₀ > ... > d_{R−1} = t. At level i choose dᵢ₊₁ free coordinates
uniformly in each parent and order children lexicographically by
the other coordinates, zero first. Independently move each remaining
index, both labels together, to the early or late end of its parent
with probability ηᵢ each, using public order within each end.
Generate the full reference tree ignoring removals too.

The final t-cube at each leaf uses a fresh uniform free coordinate j.
Write S for indices in the cube omitting j. In the reference order put

1. all a_{S+j},
2. consecutive blocks (a_S, b_{S+j}) in increasing order of independent
   uniform [0,1] times, one per block,
3. all b_S.

The first and last parts use public order. In the moved order apply
one more independent round of early and late guards, with probability
η each, **before** using this list on the remaining labels. A block
can be reduced to one label or disappear. Put H equal to the number
of guard labels over all levels. Then E H ≤ 2n(η + ∑ ηᵢ).

In the reference order, earlier cubes span exactly their unit
coordinates. Indeed removing a fixed one-bit leads to an earlier
cube, and each earlier cube includes all its units. After part 1
the middle blocks are independent parallel pairs. Modulo earlier
units the only surviving term of b_{S+j} is e_S. Thus even an
arbitrary rearrangement of the middle works for this rank assertion.

## What the first rounds see

Use the [selection exposure argument](../lower-bounds/SELECTION_BARRIER.md#boundedly-many-batches).
After a batch expose that level's choices. Discard a child if
a query cutoff reaches its interior with two distinct queried
indices there, and reveal discarded interiors. In a surviving
parent all earlier reports allow **any** rearrangement of the
remaining labels respecting a_S before b_S. Future local choices
still have their original law. We can expose the block boundaries
in the analysis since earlier choices determine their counts.

Briefly, a quota boundary can reach only one parent. For m distinct
queried indices in that parent, G guards at the queried end satisfy
m Pr[G < k] ≤ k/ηᵢ by stopping at the kth such guard. A collision
in a child requires keeping free one of ≤ m−1 coordinates
distinguishing all queried indices. These events are independent.
Thus for Qᵢ the quota of round i+1 the number Z of labels in discarded
reference subtrees satisfies

    E Z ≤ ∑_{i=0}^{R−2} 2^(dᵢ₊₁+1) dᵢ₊₁ E Qᵢ / (ηᵢ dᵢ).

The changed columns and terminal rule preserve every within-index
order, which is all this argument uses.

## The last round

Split time into L equal bins in each terminal cube. For a final
query mark every queried middle block in a bin if that bin contains
two **distinct** queried labels on opposite sides of the cutoff.
Only one bin in one surviving cube can qualify. Across the batch
take the union. If Y counts marks then

    E Y ≤ (4/L + 1/t) E Q_{R−1} / η.

To prove this, condition on the earlier exposures, query and
relevant cube. Let m count distinct remaining queried indices there.
A mark requires G < k for the final guards at the queried end.
As before m Pr[G < k] ≤ k/η.

Condition on the guards and j. There are h ≤ m distinct queried
middle blocks. Given their permutation, the rank of the last
block with a selected occurrence in query direction is fixed if
it exists, independent of the sorted times. This uses only counts
and works for repeated labels. Whenever a bin qualifies this
block lies in it.

At any fixed rank the expected number of **other** clocks within
1/L is at most 2h/L. Indeed the h+1 spacings including the ends
are exchangeable by constant density on the simplex. The distance
to the bth neighbour on one side has the law of the bth smallest
clock. Sum its probability of being ≤ 1/L over b, extending to h.
This gives the expected number h/L in the first interval. Count
both sides. If another queried block is in the bin, charge at
most twice the number of others, hence at most 4m/L in expectation.

Otherwise a mark requires both distinct labels of a single block
in the query. Their indices differ exactly at j. Thus j must be
one of the at most m−1 distinguishing coordinates, an event of
probability at most m/t independent of the guard test. This proves
the bound. The last guards matter. Without them the maximum of
b_T and all a_{T−i} compares the matched pair whenever j belongs
to T, since the other queried units were placed in part 1.

## Keeping whole pairs despite guard moves

In each surviving cube and bin take the intact unmarked blocks.
Move these to the end of the bin and allow **all** permutations of
their labels. Every final report is preserved. Any comparison
between different labels inside the bin implied directly by a
cutoff has both blocks marked. Comparisons to other bins have
unchanged direction. The original within-index constraints remain
true since the other label of an intact index is in part 1 or 3.
Here intact means neither of the two contributing indices was
moved to a guard position. Apply the corresponding reordering
also in the reference bins, so the two scans still agree off guards.

There are at least n/4 − Z − H − Y intact unmarked blocks in
these segments. For one such segment compare its three slice ranks
M,N,D after contracting all earlier labels in respectively the
reference order, moved order, and common subsequence without guards.
M is a direct sum of the pairs. Both D−M and D−N are nonnegative
and nondecreasing on this segment by diminishing returns. Write
b for their sum at its full set. The oscillation of N−M is ≤ b.
Moreover ∑ b ≤ 2H. Inserting guards can only decrease the rank
increments of the nonguards, and loses at most H in total in
either order. The segments are disjoint.

By [summand stability](../ideals/SUMMAND_DISTANCE.md) after contracting
some segment labels and restricting to retained pairs we recover
all but at most 2b of its pairs in N. We can place the contractions
first and the deleted labels last because the segment was freely
permutable. Thus each segment supplies its retained pairs at **one**
legal frontier. All the segments also concatenate to witness A,
since the reorderings preserve segment sets. With at most
B = Ln/2^(t+1) segments we obtain

    min(A, B K) ≥ n/4 − Z − 5H − Y.                         (1)

This avoids losing a whole large bin for each moved guard.

## Scales

For fixed R take η and every ηᵢ sufficiently small depending on R
and set L = ⌈c C/η⌉ with c sufficiently large. For R = 1 take t = d.
For R ≥ 2 first take dᵢ₊₁ = floor((log₂ dᵢ)/2) until reaching
D = d_{R−2} = Θ_R(l_{R−1}). For the last split choose

    t = floor(log₂(D/(c' C log₂ D)))

with c' sufficiently large depending on R. Then 2^t t/D ≤ 1/(c'C),
and t = Θ_R(l_R). By making c_R small we ensure C/(ηt) is small
in both cases. The earlier coefficients times C tend to zero since
C log dᵢ / √dᵢ does. Thus E[Z+5H+Y] ≤ n/16. With probability at
least half (1) is ≥ n/8. Average over input orders to fix an order
with this probability over the private coins.

For fixed C and a desired large constant K₀, take L as above,
η a small absolute constant and terminal t a sufficiently large
constant so C/(ηt) is small and 2^(t+1)/(8L) > K₀. Use the
[backward guard schedule](GUARDED_CUBES.md#choosing-the-scales)
ending at this t, with penultimate dimension at least a sufficiently
large constant T depending on C,t. Earlier guard probabilities
halve going backwards, while the preceding dimensions grow at
least eightfold. This keeps every discard coefficient small enough
and uses log* n − O_{C,K₀}(1) rounds including the last. Pad shorter
algorithms with empty batches. The constant probability conclusion
rules out any prescribed bound on expected log(2+K) by choosing K₀
large enough.

[Lean](../../LinearMatroid/FrontierCubes.lean) checks the rank rescue
from the two monotone losses and summation in (1). The
[distinguishing-coordinate argument](../../LinearMatroid/BatchSelection.lean)
is also checked. The cube construction, probability bounds and
round schedules are written proofs. This gives no superlinear lower
bound for fully adaptive optimisation.

[Small binary checks](../../scripts/check_frontier_cubes.py) run 1,500
terminal cubes in dimensions two through four. They replay unordered
selections with repeated labels after rearranging each retained
segment, check the total rank charge and search internal contractions
for the guaranteed number of pairs. They do not test the asymptotic
probability estimates or the outer rounds.
