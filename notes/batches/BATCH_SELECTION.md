# Unordered selection on overlapping sets

There are n ≥ 1 keys in an unknown strict order. Each row contains
arbitrarily many occurrences of those keys. Break ties within a key
by a public order on occurrences. Row i asks for its kᵢ cheapest
occurrences **as an unordered set**. Rows, multiplicities and quotas
are known. Discard zero requests and cap quotas at row lengths.

**Theorem.** For K = ∑ kᵢ all answers together take

    O(n log₂(2 + K/n))

expected comparisons on every input. In particular a partition
matroid with arbitrarily many occurrences and rank O(n) costs expected
linear comparisons. For each row one can instead ask for the smaller
of the selected and rejected sides, batching the two directions
separately. A single order statistic is also available from either
side. No claim about RAM time follows.

The proof uses [set extrema](../../THEORY.md#verification-and-sampling) and
our [comparison graph theorem](../entropy/STAR_ENTROPY.md). We give a simpler
route for K = O(n) at the end.

## A graph with few surprises

[Two-sided bucket peeling](BUCKET_GRAPH.md) gives a direct proof
using only set maxima. Here is the earlier entropy proof.

Specify any graph of comparisons on the keys and guess one direction
per edge. Let W count wrong guesses. We can learn **all** directions
at expected cost O(n log₂(2+W/n)) on each order, without knowing W.

The actual indegrees determine the orientation. For instance assign
each vertex its true rank. Among orientations the actual one uniquely
maximises the sum of ranks of the heads. Equal indegrees would give
the same sum. Encode for each vertex the numbers of incident errors
entering and leaving it, enough to recover the indegrees from the
guesses. The 2n counts sum to 2W. A prefix code for a nonnegative
integer a of length O(log₂(2+a)) suffices (write the binary length of
a+1 in unary and then its bits). Concavity gives total length
O(n log₂(2+W/n)). Use the pointwise graph theorem with mass at least
2 to the minus this length for each answer, possible by the prefix
inequality. Arbitrary off-graph comparisons are allowed.

With no guesses, a graph of h edges therefore costs
O(n log₂(2+h/n)). Requests can repeat and graph directions are
requested only once per unordered pair. If guesses conflict choose
one occurrence per pair. Its errors are still bounded by total
occurrence errors. Within-key comparisons are free.

## Selection when the total row length L is affordable

Here we prove the same bound with L in place of K. The point is to
pay logarithmically even for L far above n. Put D = max(2,ceil(L/n))
and s = D³. For rows of length at most s request all pair directions.
For each longer row of length l and quota k draw s independent
uniform occurrences with replacement and request all pair directions
in the sample. This first graph has at most Ls edges. The cost is
O(n log₂(2+L/n)) since Ls/n ≤ D⁴.

In the sorted sample put a = ceil(sk/l). Take positions a−2D² and
a+2D² as lower and upper pivots, counting from one, using infinities
out of bounds. In a second graph compare the entire row to the two
pivots. Use exact linear selection and partition inside this closed
bracket if it contains rank k. Otherwise use exact linear selection
on the whole row. The rank test is available by counting. Keep all
items below the bracket when it succeeds, and within it use the
adjusted quota. Repeated draws of one occurrence are harmless.

**Expected final scan.** For analysis let N(j) count sample draws
among the first j true occurrences. Its mean is sj/l and its variance
at most s. With probability at least 1−4/D the counts at

    k−1, k, max(0,k−h), min(l,k+h),     h = ceil(4l/D)

all differ from their means by less than D², by Chebyshev and a
union bound. On this event N(k) reaches the lower index and N(k−1)
is below the upper index. When k−h > 0, N(k−h) is below the lower
index since its mean is at most sk/l−4D². When k+h < l, N(k+h)
reaches the upper index by the reverse inequality. Thus the bracket
contains rank k and at most 2h+1 items, including when one end clips.
Outside the event we spend O(l). This gives O(l/D) expected work
for each long row and O(n) in sum. The two graph calls and scans
prove the bound for total length L.

## Removing all dependence on row lengths

Assign each occurrence independently to one of 2k buckets in its
own row. Obtain the minimum occurrence of every nonempty bucket with
one set minima batch on n keys and at most 2K sets. A repeated key
uses its earliest occurrence in that bucket. Use the preceding
total-length algorithm on the lists of minima to find each kth
minimum, with infinity when fewer than k buckets are occupied.
Call this threshold p.

Keep all row occurrences at or below p. At least k survive. For a
fixed true order this keeps exactly the prefix ending at the first
appearance of the kth different bucket, or the entire row if this
never happens. While scanning that prefix the next occurrence has
probability at least 1/2 of hitting a new bucket. The expected length
is at most 2k by summing the waiting times. No scan in true order
is performed.

To identify these prefixes ask for all comparisons to finite
thresholds in a single graph. Guess that every occurrence lies above
its threshold. The number of errors is bounded by the total kept
length L', including rows retained in full. Thus E L' ≤ 2K pays for
this graph by concavity and the few-surprises bound. Finish by
running the total-length algorithm again on the retained rows.
Condition on their actual contents before using fresh coins.
Concavity again yields the claimed bound.

## An elementary reduction for linear output

For K = O(n) take the same bucket minima and find thresholds by
ordinary selection in each list. To report the occurrences cheaper
than their row thresholds, regard them as requested strict inequalities
between keys. Settle same-key tests directly. In one round, for each
active row find its cheapest remaining neighbour, and for each active
key its dearest incident threshold. Use batched extrema and compare
the results to the corresponding thresholds and keys. Report and
remove every successful edge found, and retire vertices whose best
edge failed. All edges incident to a retired vertex were invalid.
Every vertex surviving to the next round is incident to a newly
reported edge. Thus subsequent active vertex counts sum to at most
twice the output size. This costs expected O(n+K) including ordinary
selection on the retained occurrences. Only the linear set extrema
bound is needed here.

## Scale and limits

The logarithmic dependence on K/n is sharp up to the sorting cap
for worst families. In disjoint groups of b keys ask for the minimum
of every pair. This uses Θ(nb) total quota and determines independent
sorted orders, requiring Ω(n log b) comparisons by counting. A single
minimum over all keys already needs n−1 comparisons for K = 1.

For an arbitrary matroid the procedure can for example inspect the
kᵢ cheapest possible replacements for each member of a proposed
basis, with different budgets per row. It also solves any batch of
overlapping uniform projections of total rank O(n). Choosing fruitful
rows remains essential. [Selection barriers](../lower-bounds/SELECTION_BARRIER.md)
bound how much a fixed batch or boundedly many batches can accomplish.

[Lean](../../LinearMatroid/BatchSelection.lean) verifies the stopping-time
recurrence bound and orientation uniqueness from the histogram of
cheaper endpoints (equivalently reverse all edges above). The graph
coding, concentration and composition are written arguments.
[Reference tests](../../scripts/check_batch_selection.py) use known ranks to simulate
graph and extrema answers. They do not implement the graph learner.
