# How many random bits does a noisy tree need?

For the [binary shuffle problem](WINDOW_BATCH.md), allow at most t ≥ 1
possible comparison batches. The algorithm chooses one before seeing
any results. The distribution is arbitrary and the decoder may use
unlimited randomness. On every order within D deletions of a shuffle
it must predict a rank-sized set missing at most 65D winners in
expectation.

**The worst-case expected comparison cost for 0 ≤ D ≤ n/1024 is**

    Θ(n + n log₂(D+2)/t).

Thus the random bits needed to choose a batch of linear size are
log₂ log₂(D+2) up to an additive constant. A single seed works for
every fork, including on very unbalanced trees. The upper bound is
on maximum batch size, and achieves expected error at most 65d for
the actual deletion distance d ≤ D. The lower bound holds on the
simple connected binary family at sizes n = 2N+1 for powers of two N.
One can pad to general sizes with loops as detailed below.

The tradeoff resembles [shared seeds for clone groups](../rivals/BATCH_SEEDS.md).
There are no assumptions on the matroid here. The structure is a
promise about the weight order. If the tree is hidden in a menu
of 2^B trees and adaptive comparisons are allowed, enumerate their
swaps and apply [bucket retries](../entropy/BUCKET_RETRY.md) with
bucket size one and k = 1. This certifies a chain omitting at most
2d labels in O(n+B) comparisons. The batch theorem uses a known tree.

## Colour the traversal once

Round t down to a power of two (losing less than a factor two).
Colour the leaves cyclically with t colours in public traversal
order. Draw one uniform colour. Fix any d deletions witnessing
a shuffle. At each fork take the two adjacent windows of s leaves
each as in [window votes](WINDOW_BATCH.md#windows-and-votes),
where s is the smaller child size. Erasing the smaller child of
each mistaken fork and the original deletions suffices to recover
a common subsequence, hence bounds missed winners on any matroid.

We use a covering fact twice. If every interval in a family has
length at most K times the number of marked positions inside it,
their union has size at most 2K times the total number of marks.
Take an inclusion-minimal subcover of the union. No point can be
covered three times. In left-endpoint order the right endpoints
increase too, so the middle of three overlapping intervals could
be removed.

### Large windows, s ≥ t

Each side contains at least ⌊s/t⌋ leaves of the chosen colour.
Match arbitrarily that many across the gap and vote by majority,
capping the count at 2D+1. A capped vote is always correct. If
the uncapped vote is wrong, at least half its comparisons touched
a deleted leaf of this colour. Thus the full window of length 2s
contains at least s/(4t) such deletions. Ties may go either way.

If the chosen colour has u deletions, the union of all these
wrong windows costs at most 16tu erasures by the covering fact.
Its expectation is at most 16d. **The same deletions pay just once
even across different scales**, because all votes used the same
colour.

Take J = ⌈log₂(t(2D+1))⌉. Multiplying the comparison count by t
gives at most the sum over forks of min(s,2^J), bounded by n(1+J)
by the [fixed batch estimate](WINDOW_BATCH.md#fixed-batch).
Dividing back gives O(n + n log₂(D+2)/t).

### Small windows, s < t

Put j = ⌊log₂ s⌋ and r = 2^j. Reduce the colour modulo r to get
a uniform row of a public table. Use a fixed matching of the s
pairs of positions across the gap. A row names 2k+1 votes from
this matching with replacement, where k = 8(j+1)³. Repeated
queries may be shared. The table depends only on s.

**Table lemma.** For any set of w < s/8 contaminated pairs, at
most w/(j+1)² rows have a contaminated majority.

To see existence draw all entries independently and uniformly.
For a fixed set the failure probability per row is at most

    2^(2k+1) (w/s)^(k+1) ≤ 2^(−k).

For w ≥ 1 put l = ⌊w/(j+1)²⌋+1. The probability that *some*
such set of size w spoils l rows is at most

    s^w r^l 2^(−kl) ≤ 2^((j+1)w + jl − kl) ≤ 2^(−3(j+1)).

Here w < (j+1)² l. Summing over fewer than 2^(j+1) possible
positive w gives a strict bound below one. Zero is automatic.
Finite search for a good table uses no weight comparisons.

If at least s/8 labels in the window were deleted, discard the
whole window for the analysis. The union costs at most 32d by
the covering fact. Otherwise each contaminated pair uses at least
one deletion, and the expected cost of discarding the smaller
child on failure is at most

    s w / (r (j+1)²) ≤ 2w/(j+1)².

At each j the windows cover each position at most four times, as
in the [random batch proof](WINDOW_BATCH.md#random-batch).
Summing over levels costs at most 16d since Σ_{i≥1} 1/i² ≤ 2.
Including the original deletions gives (16+32+16+1)d = 65d.

At most n/2^j forks have smaller child size at least 2^j, by
induction on the tree. Hence the small-window comparison cost
is at most n Σ_{j≥0} (16(j+1)³+1)/2^j = 834n. For the cubic sum
telescope 2P(x) − P(x+1) = 2x³ with P(x) = 2x³+6x²+18x+26.
This deliberately loose constant makes the table argument simple.

## A lower bound even for biased seeds

Let Q be the expected comparison count. Condition on batches of
cost at most 3Q, an event of probability at least 2/3 independent
of the input. Their union has at most 3tQ tests. From their
answers a fixed graph with randomised decoding simulates the
conditional algorithm with expected misses at most 98D per input.

Use the [dyadic lower bound](WINDOW_BATCH.md#a-sharp-obstruction-for-a-fixed-batch).
For D ≥ 1 at scale s ≤ D take the ⌈210D/s⌉ least queried blocks.
Their combined half-size is between 210D and 211D, which fits
inside N/2. If the graph used fewer than N/500 crossing tests
at the scale, fewer than D would touch the selected crossings.
Moving one endpoint of each to the front in both orders leaves
identical transcripts at basis distance at least 208D, exceeding
twice the error allowance. So 3tQ = Ω(n log₂(D+1)). The random
bottom-block bound Q ≥ N/2 − 65D gives the remaining linear term.

For general sufficiently large n take a direct sum of as many
copies of size 2N+1 as fit, for N the largest power of two at
most n/32. Use a public binary tree concatenating the copies
and pad with loops placed last. At every s ≤ D the same block
selection works across all copies. Indeed s ≤ N/2 and the total
available half-size is

    ⌊n/(2N+1)⌋ N/2 ≥ (n−2N−1) N/(4N+2) > 211n/1024

for large n. Replace N in the crossing test budget and bottom
block count by the sum of N over copies. The resulting matroid
is binary, with no connectivity claim in this padded case.

## Checks

[WindowSeeds.lean](../../LinearMatroid/WindowSeeds.lean) proves
the capped tree cost, the colour density inequality, the table
exponent, the redundant interval step, the cubic identity, the
fork count and the final distance contradiction. The probabilistic
construction, charging and matroid argument are written proofs.
