# What if we skip sorting the anchors?

The [slot transfer](SLOT_TRANSFER.md) makes a single comparison for
each outsider against a threshold in the sorted anchors. There are
two quite different ways to use the freedom to choose priorities.

## Local errors only

Let G be the true optimum. At any true prefix S = Fₜ ∪ X let D be
**any initial segment** of the public priority restricted to the active
set Aₜ. The transferred basis B satisfies

    r(S) − |B ∩ S| ≤ |(X ∩ G) minus D| + |D minus (X ∪ G)|.    (2)

Indeed the local greedy basis Wₜ takes D to its full local rank. Thus

    r(Fₜ) + |Wₜ ∩ X|
      ≥ r(Fₜ ∪ D) − |D minus X|
      ≥ |G ∩ Fₜ| + |G ∩ D| − |D minus X|.

Use the transfer inequality and r(S) = |G ∩ S|. The two terms
on the right of (2) count an omitted earlier winner and an included
later loser. The cut D can change at every price prefix, with no need
to find the cuts algorithmically.

In particular give any prediction H on the outsiders first priority,
in arbitrary order. At each prefix we pay only for false negatives
already present and false positives still absent, **among the active
labels only**. An error outside its activity window costs nothing.
If the sum of these counts over the n actual nonempty prefixes is O(n),
[prefix repair](../repair/PREFIX_REPAIR.md) is linear in expectation. A sufficient
condition is a linear sum, over mistaken labels, of the number of
prefixes where the label is active. This allows linear total errors.
When H is correct all deficits vanish, so B = G.

## A lower bound on reproducing the tests with a fixed priority

Suppose the anchors themselves are unsorted. Even predicting just the
early/late bits of the specified slot procedure with expected error
at most εm on every input, for any fixed ε < 1/2, requires
Ω_ε(m log m) worst-input expected comparisons. This holds with m
anchors and m outsiders on the uniform matroid of rank m. It concerns
the prescribed tests. Selection solves the matroid in linear time.

Give every outsider the full range of slots [0,m], with public priority
x_m, x_{m−1}, …, x₁. At slot t the first m−t outsiders win in the
local problem. Hence the bit at xᵢ asks precisely whether xᵢ is cheaper
than the i-th cheapest anchor. No thresholds have to be reported.

Choose a uniform permutation π of the anchor labels. Make m consecutive
pairs in increasing index order, pair i containing xᵢ and anchor π(i).
Use independent fair coins for their internal orders. The x's are
even sorted in the input, although the prescribed procedure uses
full slot intervals and reverse priority. One may give this extra
information to the simulator. A comparison can detect coin i only by
directly comparing the two members of pair i. Conditional on π and
the algorithm's random tape, flipping an unqueried coin preserves
the entire transcript and the answer. Thus the expected number of
distinct pairs hit is at least δm, with δ = 1−2ε.

Here are the details that make the hidden permutation expensive even
for randomised algorithms. Write Q for mean comparisons over the
inputs and coins. With probability at least δ/2 the algorithm hits
at least t = floor(δm/2) pairs, since the hit count is bounded by m.
By Markov, with probability at least δ/4 it both achieves this and
finishes within q = ceil(4Q/δ) comparisons. Fix a random tape attaining
at least that joint probability over inputs.

A binary tree of depth q has at most 2^q terminal transcripts after
truncation. For a successful transcript mark the comparison indices
of the first t distinct hits with a q-bit mask. The transcript and
mask determine those t assignments of π, leaving at most (m−t)!
permutations. We do not need to reconstruct any of the internal coins.
Consequently

    δ/4 ≤ 2^(2q) (m−t)! / m!,

forcing Q = Ω_ε(m log m). The same proof works for any priority
fixed before the adversary chooses the prices, by naming the outsiders
in reverse priority order.

## Why private random priorities change this example

On the same uniform problem with full intervals, choose the priority
uniformly **after** the input is fixed. For every fixed η > 0 one
can now predict its early/late bits with at most ηm expected errors
in O_η(m) comparisons. Partition the anchors into consecutive rank
buckets of size at most max(1,floor(ηm)) by selection. Find their
extrema. For each x compare with both ends of just the bucket containing
its assigned rank. Guess if unresolved. For fixed x at most one bucket
straddles it, and its assigned rank is marginally uniform. Singleton
buckets always settle the test. Summing the error probabilities gives
the claim without any independence between assignments.

This last argument gives approximate tests only. In particular it
does not assert that the resulting random priority has small local
deficit. The original aim is to choose priorities that are both
cheap to use and accurate enough for optimisation.

[Lean](../../LinearMatroid/SlotPriority.lean) proves the local inequality
used for (2), the error charge for a flipped unqueried bit and the
factorial ratio estimate. The distributional lower bound, transcript
encoding and random priority analysis are written proofs.

[Random priorities](RANDOM_SLOTS.md) give an equivalent formulation of
the general problem via noisy predictions just before contractions.
