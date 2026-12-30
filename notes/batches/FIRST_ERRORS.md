# Find the first k wrong predictions in a comparison list

Take n labels with strict prices. Give an arbitrary priority list of
distinct unordered pairs, with a guessed orientation for each pair.
The guesses and priority are public. Return the first k mistakes in
list order, or all mistakes if fewer exist. A list may be quadratic
and the guesses may disagree with one another transitively.

**Theorem.** For k ≥ 1, this takes expected

    O(n log₂(2 + k/n))

comparisons on every order. In particular the first mistake, and
even the first n mistakes, cost expected O(n). There is no dependence
on how many mistakes occur later. We use the
[graph correction algorithm](BUCKET_GRAPH.md) on one random prefix
per recursion level. All work on the list itself is free.

## Algorithm

On at most one label return the empty list. Otherwise sample each
label independently with probability 1/2. Recursively find the first
k mistakes on the induced list, keeping the original indices and
the same k. Take the original prefix through the kth sampled mistake,
or the whole list if there were fewer than k.

Correct every guessed direction in this prefix by graph correction
using fresh randomness. Return the first k mistakes found there,
or all if fewer. If the prefix is proper it contains at least k
mistakes, so this is exact. A sample equal to the entire ground set
is allowed. It simply repeats the call.

## Why the prefix is cheap

Fix all prices. Look at the subsequence consisting only of mistakes.
Let W be the number of its entries in the chosen prefix. An error e
is counted precisely when fewer than k earlier errors were sampled.
For each counted pair (sample S, error e), force both endpoints of e
into S. This can add at most d earlier sampled errors, where d bounds
the number of earlier errors incident to either endpoint of any error.
We can always take d = 2n. Thus e now occurs among the first k+d
sampled errors. Each image (enlarged sample, e) has at most four
preimages. All samples are equally likely, giving

    E W ≤ 4(k+d).

This avoids any independence assumption about adjacent edges.
The algorithm does not know which entries are erroneous.

Conditional on the current size m and list, Jensen's inequality for
the graph correction bound gives an expected local charge at most
a constant times m log₂(2+k/m). The expected size at depth j is at
most n/2^j. The function m log₂(2+k/m), continued by zero at zero,
is increasing and concave. Jensen again bounds the bill there by

    O((n/2^j) (log₂(2+k/n) + j)).

Summing proves the claim, and the shrinking expectation proves almost
sure termination.

The order of growth is necessary in the worst case for
1 ≤ k ≤ n(n−1)/2. Testing whether a fixed proposed total order is
correct requires its n−1 adjacent comparisons on the agreeing input.
For k ≥ n use disjoint groups of size 1+floor(k/n), ignoring a short
last group. List every within-group pair. There are at most k tests,
so the mistakes determine every group order. Counting their independent
permutations gives Ω(n log₂(2+k/n)) expected comparisons under the
uniform distribution, hence also on a worst input.

## Application to changing proposals

For a [walk of bases](../projections/MERGE_WALK.md), simulate the
deterministic continuation in which every incumbent wins. Use the
theorem to find its first wrong prediction. All preceding batches
are now settled, however many comparisons the simulation proposed.
[One augmentation](../projections/AUGMENT_MERGE.md) is nonadaptive,
so finish that entire changing batch in at most n further comparisons
and restart. Preserve just the simulated transcript when defining
future steps, ignoring extra information from the search. A repeated
known comparison requires no test. An impossible simulated branch can
be stopped at the first contradiction, which guarantees some tested
prediction failed.

If b batches actually change the running answer, the total is expected
O(n(1+b)), or the sum of the numbers of distinct labels in the
respective simulated searches and changing batches up to constants.
An explicit simulation through the first failed batch can also be
raced against the search to pay at most a constant times the smaller
bill for each phase. This bound depends on the number of changing
batches. It does not bound that number by a constant. Later mistakes
in a simulation can concern comparisons the corrected run never makes.

[FirstErrors.lean](../../LinearMatroid/FirstErrors.lean) proves the
endpoint flip involution, the rank shift and the summed prefix bound
for a list of samples invariant under each endpoint flip. The uniform
sample law has this symmetry. The recursive cost, graph correction
invocation, lower bound and application are written proofs.
