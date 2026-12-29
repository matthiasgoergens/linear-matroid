# Two unavoidable minors in a long sequence of pairs

[One sample for every surviving order](../sampling/UNIFORM_FILTER.md) gives deterministic O(n log₂(2t)) comparisons when Dₜ, the direct sum of t parallel pairs, is excluded as a minor.

**Update.** [Hidden prices](../prices/PRICE_CHAIN.md) give expected linear
comparisons with just the Dₜ exclusion.

Write Dₜ for the direct sum of t parallel pairs. Write Sₕ for the
**staircase** on h ordered pairs, where the first i pairs have combined
upper quota i. Dₜ lets each pair send at most one delegate. Sₕ lets
an unused place pass to a later pair. Both have rank equal to their
number of pairs.

**Theorem.** An arbitrary matroid with neither Dₜ nor Sₕ as a minor
admits deterministic minimum-basis optimisation using **O(nht) weight
comparisons**. There is no representability, connectivity or line-length
assumption. The algorithm is median recursion with unique-basis stopping.
It does not need h or t. Only comparisons are charged.

This answers a structural question about [reciprocal width](RECIPROCAL_WIDTH.md).
A minor-closed class has bounded paired size **if and only if** it
omits some Dₜ and some Sₕ. Equivalently it must omit some Dₜ and
some nested matroid, using the chain-of-upper-quotas convention below.
Both unavoidable families themselves have linear algorithms. This is
a classification for a particular parameter, not a hardness claim.

[Lifting a paired minor](PAIR_TOWER.md) treats the case excluding D₂
even when the staircase size is unbounded.

## What a long sequence supplies

A slice is the restriction to a part after contracting all preceding
parts. Work on a sequence of pairs (aᵢ,bᵢ) each of whose slices is a
parallel pair. We may discard any positions by contracting their a
labels and deleting their b labels. This preserves the other slices by
[the preprocessing lemma](FLAT_PACKING.md#preprocessing-slices).
The a labels of any tail are independent over the entire preceding
prefix and span the tail over that prefix.

**Packing or staircase.** For fixed h ≥ 1 put

    K(1) = 1,
    K(t) = 1 + ∑_{m=1}^{h−1} (1 + 4^m m K(t−1))      for t ≥ 2.

Any such sequence of at least K(t) pairs has Dₜ or Sₕ as a minor.
In particular K(t) ≤ (1+h² 4^h)^(t−1).

Induct on t. One pair suffices for t=1. For t>1 start with the first
pair as S₁. Suppose the retained prefix P is now Sₘ, with m<h.
We will either extend it to Sₘ₊₁, using up at most 1+4^m m K(t−1)
tail positions, or finish with the desired minor. All tests in this
argument use the unweighted matroid.

### When can the next pair extend the staircase?

Contract all the a labels of the remaining tail **for the test only**.
This projection has rank m and preserves all ranks on P. Each candidate
b in the tail is tested against the hyperplanes of P. More precisely,
call b good if it is outside the projected span of every independent
(m−1)-subset of P, including the empty set for m=1.

If b is good, skip the intervening positions and append its pair (a,b).
The larger staircase is now a restriction of the current minor.
Indeed either a or b alone is independent over P, by the slice
condition. Taking both is allowed by the staircase exactly when the
chosen independent subset A of P has size at most m−1. Extend A to
an independent (m−1)-set H in P. The test says b still raises rank
over H after contracting a and the other tail representatives. Hence
it raises rank over A with just a and the skipped representatives
contracted, by diminishing returns. This proves every allowed set
independent. Conversely the old quotas remain valid, and total rank
is m+1. All later slices remain available for the next step.

### When many extensions fail

If none of the next 1+4^m m K(t−1) candidates works, assign each a
witness H. There are at most 4^m choices, since P has 2m labels.
Keep m K(t−1) candidates with the same witness and skip all other
tail positions. In the projection by their a labels the retained b
labels together have rank at most m−1. Skipping preserves this test
because it contracts exactly the other representatives.

Group the retained tail into m successive batches of k = K(t−1)
pairs. In the projection, let f(i) count the rank of the b labels in
the first i batches. Since f(0)=0 and f(m)<m, some batch adds zero.
Let S consist of all q pairs before this batch in the tail, R be the
batch itself, and B its k representatives. S can be empty. Skip all
positions after R. Write r for rank after skipping. If the equal
projected ranks before and after the batch are u, then

    r(S) = q+u,      r(S ∪ B) = r(S ∪ R) = q+k+u.

Indeed the representatives of R are independent over P ∪ S, and the
projection contracted the q+k representatives. Over P the gain of S
is q, so contracting S can cost the earlier part at most u<m ranks.

Now apply the [rank split](FLAT_PACKING.md#why-at-least-one-left-slice-survives).
After contracting S, the prefix P and batch R are in direct sum.
At least one of the m old slices survives on the left because the
rank gain of S cannot drop at all m steps. The right side is the
original sequence of k slices after contracting P and S. Apply induction
there. A staircase on the right finishes the proof, and Dₜ₋₁ there
combines with the surviving left pair to give Dₜ. This proves the
recurrence. No simultaneous matrix representation of the tests is
needed.

## From minors to comparisons

Split at the actual median while the current minor has more than one
basis. Use restriction below and contraction of the cheaper prefix
above. Each depth gives slices of one ordered partition, inserting
the skipped intervals. A nontrivial slice contains a parallel pair as
a minor, by contracting all but two elements of a nonsingleton circuit.
Thus K(t) nontrivial calls at one depth would yield the sequence in the
lemma by simultaneous preprocessing. With both minors excluded, at
depth d the total charge is O(min(n,K(t)n/2^d)). Summing gives
O(n(1+log K(t))) = O(nht). The same reasoning bounds the maximum
paired size. Conversely Dₜ and Sₕ are themselves paired, which proves
the classification.

## Why the staircase represents nested quotas

Order the n labels so each set in the quota chain is a prefix.
Replace each prefix capacity, including at missing prefixes, by the
actual rank of that prefix. This preserves independence because all
original constraints are implied and all added ones are valid. Write
rᵢ for those ranks with r₀ = 0. Each increment is zero or one.

Use Sₙ, one pair per label. When rank rises delete the partner.
When rank stays flat contract the partner. All partners to be contracted
form an independent set since there is at most one per pair. In the
first i pairs exactly i−rᵢ places are now occupied by contracted
partners. The remaining quota is exactly rᵢ, proving the minor claim.

Thus within a minor-closed class forbidding any fixed nested matroid,
the sole remaining obstruction to bounded paired size is the family
of independent parallel pairs. In particular this explains why
excluding just one of the two patterns cannot suffice for this method.

## Checks

[Lean](../../LinearMatroid/PairStair.lean) verifies the zero-gain batch
argument, the conversion of batch rank counts into the full rank split
via [FlatPacking](../../LinearMatroid/FlatPacking.lean), the two-label rank
increase and quota accounting. The iterative extraction, pigeonholing
and global comparison bound are written proofs.

[Witness checker](../../scripts/check_pair_stair.py) takes a rank oracle on a sequence
of pairs. It returns explicit contracted and retained labels, deleting
the rest, and checks all subset ranks of returned witnesses. Below the
threshold its greedy search may return no witness even if one exists.
