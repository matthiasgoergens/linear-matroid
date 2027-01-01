# Predict how many times each key wins

[Capped count correction](../batches/COUNT_CAPS.md) charges the overlap itself for whole partitions, even with arbitrarily many blocks.

[Square-root repair](ROOT_REPAIR.md) matches the ordinary rate at
linear total count error. [Combined passes](HYBRID_PASSES.md)
give O(n H log₂(2H+k/n) log₂(2+k/n)) expected comparisons on n keys
with count error k and H = 1 + log* n.

[Iterating count repair](PRICE_ROUNDS.md) gives exact expected
O(n + k H log₂²(2H)) comparisons and a separate bound of n H^(1+o(1))
for k ≤ n H^c with any fixed c ≥ 0, H = 1 + log* n.

[Releasing a small core](CORE_REPAIR.md) improves repeated-key
count repair to O(n + k H log₂²(2H) (1 + log₂ b)) expected
comparisons, where k is the total absolute count error,
H = 1 + log* n and b = ⌈log₂(2 + log₂(n+1))⌉. New outside winners
are charged once along a path of samples.

Take any fixed family of matroids on the same n weight labels.
A label can have arbitrarily many occurrences, even in one matroid.
Break equal label weights by label ID and occurrences of a label
by a public occurrence order. Find **all the canonical bases**.

For label i let xᵢ count all its winning occurrences across the
family. Give an arbitrary integer guess yᵢ for each such count. Set

    k = Σᵢ |xᵢ − yᵢ|,     b = log₂(2 + log₂(n+1)).

**Theorem.** On each input the following are expected comparison
bounds for exact recovery, without knowing k.

    O(n + k b (1 + log₂ b))
    O(n b + n log₂(1 + k/n))

The first bound is linear for k = O(n/(b (1 + log₂ b))).
Neither the number of occurrences nor the number of matroids is
charged. All structural computation is free. The same bounds apply
to the vector x of greedy increments of **any known integer-valued
submodular function** in the hidden order.

This strengthens [batch repair](JOINT_REPAIR.md). Even when each
label appears just once per row, errors can cancel between rows.
On consecutive pairs of an increasing path of n keys, ask for the
minimum of each pair and predict the other endpoint in every row.
There are 2(n−1) wrong bits but k = 2. More generally one can give
counts without giving *any* decomposition into predictions.

## From counts to answers

Take the direct sum of the matroids on tagged occurrences. Define
f(S) as the rank of all occurrences with labels in S. This is a
normalised monotone integer submodular function, and its greedy
increments are x. Exact counts determine the canonical basis.
Indeed assign each occurrence a fictitious cost equal to its key's
true position times a large constant plus its public tie index.
Use a common total tie order respecting each row. All costs are
distinct when the constant exceeds the number of occurrences.
The optimum is unique by greedy. Among bases with the prescribed
counts the position term is constant, so just minimise the sum of
tie indices by unweighted enumeration. This works even if copies
of one key participate in completely different constraints.

The second bound follows directly from [one forest](../batches/JOINT_FOREST.md)
by coding the positive and negative count differences, a composition
of k into 2n bins with k sent self-delimited. For the first bound
we need a representation where count changes correspond exactly
to individual mistakes.

## Replace the constraints by symmetric copies

Subtract the constant f(∅). If necessary add an integer modular
function to make f monotone, adding the same shifts to y. For
example offset each coordinate by the negative part of its last
marginal. The difference vector is unchanged.

Make cᵢ = f({i}) new copies of each key i, with group Eᵢ, and
write E(S) for the union over i in S. Use rank

    r(Y) = min over A of f(A) + |Y − E(A)|.

This familiar construction can be checked directly. The rank is
normalised, integer and monotone, with unit increments since every
term has those increment bounds. For two sets Y,Z use minimisers
A,B. Evaluate at A∩B for Y∩Z and at A∪B for Y∪Z. Submodularity of
f and the corresponding inequality on each copy's outside indicator
give submodularity of r. Hence this is a matroid. Also

    r(E(S)) = f(S).

Indeed A=S attains this value, and adding the groups S−A to A
can gain at most the sum of their singleton values.

Order copies by key, then by local index. Each group is symmetric,
so greedy takes an initial segment. Once one copy fails, every
remaining copy fails by symmetry and diminishing returns. The
length is xᵢ by the whole-group rank formula. Predict the initial
segment of length yᵢ clipped to [0,cᵢ]. The number of wrong
occurrences is the sum of the absolute differences after clipping,
at most k. Original occurrences are only needed at final decoding.

## Repair with one coin per key and role

We give the argument for **arbitrary** predicted occurrences in
one matroid. Group by the pair (key, predicted membership), omitting
empty groups. There are N ≤ 2n groups. Keep the same two roles on
restriction throughout the repair. Occurrences with the same key
can be interleaved in the tie order.

Use the [four corners](SQUARE_REPAIR.md#four-corners), with independent
rate-p coins on groups. Release sampled predicted-winner groups
and restore sampled predicted-loser groups. Independence between
the two sides matters even if they have the same key. Recurse on
each corner with the old prediction restricted to its live ground.

On an outsider restoration retain a whole outsider group if adding
it alone to the source has any winner in that group. For a sampled
group just read its source winners. For an absent group it suffices
to check whether any of its occurrences would win individually.
Indeed until the first such occurrence, all failures leave the
prefix span unchanged. A failed group has no winner even when all
groups are restored, by predecessor inclusion. Apply this argument
in the reversed dual for row releases, reversing within-key ties
too. As usual fix the persistent row losers on restoration and the
persistent outsider winners on release, individually.

Each arrow takes expected O(N) comparisons. For an absent group at
key i, an occurrence outside the span of the source basis wins
automatically. Otherwise it wins individually exactly when some
member of its fundamental support comes later. Check same-key
members by tie index. One maximum over the union of the remaining
support keys suffices per group. Use [batched extrema](../../THEORY.md#verification-and-sampling).
Neither the number of supports nor their total size costs comparisons.
This is the [whole-key filter](../projections/LOCAL_RELEASE.md#repair-once-for-all-colours)
used on **both** sides.

If k now denotes the number of wrong occurrence bits at a node,
the combined child errors are at most 2k on every tape. This is
exactly the [corner cancellation](SQUARE_REPAIR.md#where-the-error-goes).
Only correctly predicted occurrences are fixed by a failed group
test. Each persistent mistake fixed by the other rule is still
removed individually. The expected combined child group count is

    at most 2pN + 2k/p.

Each sampled group is charged twice before filters. On each arrow
survival ignores the group's own coin. Each surviving sampled group
accounts for at least one sampled error occurrence in its polarity.
The two arrows of one polarity therefore cost at most twice the
corresponding parent error count divided by p in expectation.
Within a corner a shrunken group is still one group.

At a terminal node on N groups, use the second bound above on
the actual matroid of remaining occurrences. Predict counts by
adding the remaining predicted bits. Their net error is at most
the number of wrong bits. This costs O(N b + k), including recovery
of the exact tie-broken basis. The [single repair recurrence](REPAIR_FRONTIER.md)
with this additive terminal error, or directly
[the joint recurrence](JOINT_REPAIR.md#terminal-cost-and-recurrence),
gives the first bound. In particular nothing needs to sort all the
keys of a large predicted basis.

## Checks and limits

[Lean](../../LinearMatroid/CountRepair.lean) constructs the copy matroid
as a rank function, proves its axioms, and verifies the whole-group
identity. The earlier [group filter](../../LinearMatroid/LabelSquare.lean)
and [repair bill](../../LinearMatroid/JointRepair.lean) cover separate
steps. [Tests](../../scripts/check_count_repair.py) exhaust tiny rank tables,
predictions and count decodings and include larger random examples.
The full composition and comparison accounting are written proofs.

For a single ordinary matroid with one occurrence per label and
a bit prediction this recovers the earlier error metric. To exploit
cancellation there one would need auxiliary requests whose combined
counts are easier to predict. Such requests must be specified before
solving and their own outputs must be recoverable from the counts.

[Auxiliary pairs](../prediction/AUXILIARY_PAIRS.md) determines exactly how far
extra tasks can reduce the prediction error for two orders and
gives a coupling lower bound for general distributions.
