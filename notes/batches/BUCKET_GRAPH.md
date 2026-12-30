# Correcting guessed comparisons using only set extrema

[Prioritised errors](FIRST_ERRORS.md) give the same bound with k in place of W when we need only the first k mistakes.

**Theorem.** A graph on n keys has one guessed direction per edge.
If W guesses are wrong, we can learn every actual direction using
expected O(n log₂(2+W/n)) comparisons on each strict order. W need
not be supplied. The algorithm is always correct.

This gives a short alternative to the [orientation code](BATCH_SELECTION.md#a-graph-with-few-surprises).
The only comparison primitive is [batched set maxima](../../THEORY.md#verification-and-sampling)
and its reverse. In particular any prescribed graph of e comparisons
can be learned in expected O(n log₂(2+e/n)) by asking for the maximum
of every two-element set. Off-graph comparisons are allowed.

## Peel both ends

Represent guesses as a bipartite graph. An edge from row x to
column y guesses x ≥ y. An error is an edge with x < y.
There are at most 2n vertex copies. Isolated copies are free.

First try an integer scale D ≥ 1. At round j starting from zero let
b = D 2^j. On the remaining graph do the following.

1. At each row independently assign its edges uniformly to b² buckets.
   Compute the maximum y of each nonempty bucket. Compare it with x.
   If y > x record that error. Do the symmetric operation at every
   column on the same graph, using the minimum x in each bucket.
   Remove the union of recorded edges, remembering their true answers.
2. Check each row for any remaining error by comparing its maximum
   remaining neighbour to the row key. Check each column by its
   minimum remaining neighbour. Delete all vertices passing the
   check, finalising all their remaining edges as correctly guessed.
3. Repeat on the induced remaining graph until empty.

The check in step 2 is essential. The first step might miss some
errors. The check certifies every deletion without a probability of
failure. Every nonempty round removes at least one edge, even with
unlucky hashes. One may also record any errors seen in the checks.

## Why the cost shrinks

Condition on the graph at the start of a round. A vertex with t
incident errors disappears if all t hash separately at that vertex.
Indeed a bucket containing exactly one error necessarily reports it.
Consequently its probability of surviving is at most

    min(1, t(t−1)/(2b²)) ≤ t/b.

This uses only pairwise collision probabilities. Summing over **both**
sides bounds the expected number of vertices next round by 2W/b.
Checking only rows would leave the entire column side in every bill.

With m active vertices there are at most mb² bucket extrema and
at most that many comparisons against centres. Compute extrema
together by type, then all centre comparisons together as two-element
maxima. The checks take O(m) expected comparisons. Thus the conditional
round bill is O(m log₂(2+b)), even when most buckets are occupied.

If W ≤ nD, expected active vertices at round j are at most 4n/2^j.
Summing the bills gives O(n log₂(2+D)) since the logarithm grows
by at most j. For unknown W try D = 2^(2^i) for i = 0,1,… with fresh
coins and a budget C n 2^i per attempt. For sufficiently large C,
once nD ≥ W the failure probability from hitting the budget is at
most 1/4 by Markov. The costs through the first good guess sum to
O(n log₂(2+W/n)), and the expected tail is geometric.

## Consequences

This supplies the logarithmic error bound for [submodular spans](SPAN_BATCH.md),
[sparse maxima](SPARSE_MAXIMA.md) and [batched bases](BATCH_BASES.md)
without the entropy learner. It also allows a direct test of the
algorithm with ordinary extrema, though ordinary separate scans do
not realise the batched comparison bound. The more general
[pointwise theorem](../entropy/STAR_ENTROPY.md) still handles arbitrary priors.

[Lean](../../LinearMatroid/BucketGraph.lean) checks the isolated-error
implication, the extremum guards and the survival inequality given a
pair collision bound. The probability and total cost proofs are written. Run `python3 -B scripts/check_bucket_graph.py` for a
small exhaustive check of the peeling rule and the survival estimate.
