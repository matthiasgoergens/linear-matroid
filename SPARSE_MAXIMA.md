# Correcting a sparse set of wrong maxima

[Submodular spanning](SPAN_BATCH.md) also handles overlapping coverage
and extends the length-to-rank transfer to repeated occurrences.

On n ≥ 1 keys take any number of known nonempty sets. For each set
guess one of its members as its maximum. Let k count incorrect guesses
in the actual strict order.

**Theorem.** All true maxima can be recovered in expected

    O(n log₂(2 + k/n))

comparisons on every order, without knowing k. Structural work is
free. This strengthens [group reporting](GROUP_REPORT.md), by making
each group with centre x into a set containing x with guess x. It
also extends the [few-surprises graph bound](BATCH_SELECTION.md#a-graph-with-few-surprises)
from edges to arbitrary hyperedges. Taking all pairs within disjoint
blocks of size b with the guesses opposite the actual order on
average gives the usual worst-family Ω(n log b) sorting bound at
k = O(nb).

Use the guess as centre x and the other members as the group's
columns. It suffices to identify the incorrect groups. One final
[set maxima batch](THEORY.md#verification-and-sampling) on them costs
O(n log₂(2+k/n)) expected comparisons. Call a group positive when
it has a column heavier than its centre.

## With a scale estimate

Fix an integer D ≥ 1. The algorithm is always correct. We first
analyse its cost when k ≤ nD. Start at depth j = 0 with all centres
and all columns. Let b = D 2^j. At this level:

1. For each active centre independently hash its remaining groups
   into b² buckets, uniformly and independently per group. Compute
   the maximum of the union of the columns in each nonempty bucket
   by one set maxima batch. Request comparisons to the corresponding
   centres by one graph batch. Whenever a bucket wins, report and
   remove one group containing the witness.
2. Check by another batched maximum per centre whether any remaining
   group is positive. Recurse only on centres passing this check,
   restricting their remaining groups to a common fair thinning of
   the current columns. Use independent coins at the next depth.
3. At the surviving centres, for the still unreported groups request
   every comparison with their columns at this level, guessing the
   centre wins. Use the few-surprises graph algorithm and report all
   groups with a violation.

A positive bucket always gives one true report, and the final graph
finds all remaining positives. Empty sides stop. Each centre on descent
has already reported at least one new group at this level, ensuring
termination. As usual keep group IDs under restriction and coalesce
repeated comparison requests.

## Cost

If a centre has t positive groups at this level, it continues only
if two positives land in the same bucket. Its continuation probability
is at most

    min(1, t(t−1)/(2b²)) ≤ t/b.

Hence the expected next centre count is at most k/b ≤ n/2^j.
The expected column count at depth j is n/2^j or less. Thus the
expected sum m of side sizes there is at most 3n/2^j.

The bucket maxima and graph calls cost O(m log₂(2+b)) conditionally
on the side sizes, since there are at most mb² requests each.
For the return graph, condition just before column thinning. A group
with d positive witnesses can incur d errors only if none survive,
for expected contribution at most d 2^(−d) ≤ 1. Total expected
errors W at this depth are thus at most k. The graph cost conditional
on the realised graph is O(m log₂(2+W/m)). By joint concavity
(the perspective of the logarithm) and monotonicity, its expectation
is at most

    O((n/2^j) log₂(2 + D 2^j)).

The same bound pays for the forward calls. Summing gives the claimed
cost for D within a constant power of 2 + k/n and at least k/n.

## No estimate required

Try D = 2^(2^i) for i = 0, 1, … in sequence. Give attempt i a budget
of C n 2^i comparisons with a sufficiently large absolute C. If
unfinished discard it and start afresh with independent coins.
Once D ≥ k/n, the probability of exceeding that budget is at most
1/4 by the preceding bound and Markov. The budgets through the
first such attempt sum to O(n log₂(2+k/n)). The remaining expected
cost is bounded by a geometric series with ratio 1/2. Sorting may
replace the first attempt with budget at least the sorting cost,
ensuring termination on every tape.

## Application to basis filters

For arbitrary matroids on shared keys with sample bases known,
[group reporting on fundamental supports](GROUP_REPORT.md#a-linear-filter-for-many-matroids)
now costs O(n log₂(2+L/n)) in expectation for L light occurrences
across rows. For a common fair sample and total rank R, take
expectations to get O(n log₂(2+R/n)). Even over a nested half-sample
chain the expected **sum of all filtering costs** is bounded by
this same expression, by the [dyadic sum](BATCH_BASES.md#why-two-graph-calls-are-cheap)
with R in place of squared ranks. This pays for every return filter,
assuming each child has actually produced its optimum. The cost of
optimising the retained lists remains separate.

A useful precise target follows. Suppose arbitrary matroid batches
of **total input length** l on n keys have an unordered solver in
expected O(n log₂(2+l/n)) comparisons per fixed order. Then the
same bound holds with **total rank** R replacing l. Use the common
half-sample recursion. At each return the expected retained length
is at most twice the current total rank. Apply the hypothesised solver
and Jensen, and sum as for the filters. The converse is immediate.
Neither bound for arbitrary matroids is proved here.

The argument in this note is a written proof.
