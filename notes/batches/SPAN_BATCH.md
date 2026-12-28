# Spanning the heavier neighbours at logarithmic cost

There are centres X and columns Y in one strict order. They may
overlap. Write m = |X| + |Y| > 0. For each centre x we know a
normalised monotone submodular function f_x on subsets of Y with
nonnegative integer values. Set

    P_x = {y ∈ Y : y > x},       K = Σ_x f_x(P_x).

**Theorem.** Find sets H_x ⊆ P_x with f_x(H_x) = f_x(P_x) in
expected O(m log₂(2+K/m)) comparisons on each order. K need not be
known. Structural computation, including function evaluation, is free.

This improves the [linear-in-K bound](OCCURRENCE_FILTER.md) for large K.
For coverage functions it gives another proof of [sparse maxima](SPARSE_MAXIMA.md).
For f_x counting neighbours in its argument, H_x must contain every
heavier neighbour. Disjoint cliques of size b therefore require sorting
each clique with K = Θ(mb) and Ω(m log b) worst-case expected cost
(by averaging over independent uniform permutations).

## A tool for small budgets

For a family of such functions on u columns, with respective upper
bounds bᵢ and Q = Σ bᵢ², find the **ordered list of positive jumps**
of every function in a decreasing scan. Expected cost is
O(u log₂(2+Q/u)). Empty sides are free throughout.

Here is the extension of [batched bases](BATCH_BASES.md) to jumps
larger than one. A prefix and its jump list have the same value.
They also give the same value after adding any common set, since
every omitted zero increment stays zero by diminishing returns.

Recursively find the lists on one common fair half-sample. In each
row retain the sampled jumps. For an unsampled y, find the first
prefix of the sampled jump list over which y has zero marginal.
Discard y if the prefix is empty and retain it if no such prefix
exists. Otherwise compare y to the last member of that prefix,
guessing y is lighter. Retain y exactly if the guess fails.

This finds precisely the columns with positive marginal over their
heavier sampled predecessors. They include every full jump. Ask the
clique on each row's retained columns and scan them in the learned
order. The omitted columns have zero marginal in the full scan and
may all be skipped.

Use one [graph with guesses](BUCKET_GRAPH.md)
for the threshold comparisons and one graph for all cliques. Arbitrary
off-graph comparisons are allowed. Coalesce repeated edges, choosing
one guess per edge. The number of errors is bounded by the total
number retained. In row i the retained count Lᵢ has

    E Lᵢ ≤ 2bᵢ,       E Lᵢ² ≤ 4bᵢ² + 2bᵢ.

Indeed in true scan order retention is decided before the column's
coin. Each retained head spends at least one unit of value, so the
count is dominated by the waiting time for bᵢ heads. Sharing coins
between rows causes no problem. Thus both the expected error count
and expected clique edge count are O(Q).

For clarity, write F(u,v) = u log₂(2+v/u), extended by zero at u=0.
This increasing jointly concave function is the perspective of a
logarithm. At depth j expected columns are u/2^j and Q remains an
upper bound. By conditional graph costs and Jensen the total is

    O(Σ_{j≥0} F(u/2^j,Q)) = O(F(u,Q)),

since the logarithm grows by at most j. A full sample can be redrawn,
counting the attempt as a dummy level. Stop at one column.

## Truncate on descent, repair on return

First guess an integer D ≥ 1. At depth j take b = D 2^j. Start with
all centres and columns. On the current columns T do the following.

1. Find the ordered jumps of min(b,f_x) for all active centres by
   the tool above. Truncation preserves diminishing returns because
   each increment is capped at the remaining budget. Compare all
   listed columns with their centres in one graph.
2. If the heavier part of a list has value below b, return that part
   for this centre. It spans every heavier column because truncation
   never took effect on that prefix. Send only centres reaching b to a
   recursive call on a fresh common fair thinning T' of T. Pass the
   original functions.
3. For a returning centre let H be its child answer. Request x versus
   every y in T with positive marginal over H, guessing y ≤ x.
   Use one graph with guesses. Adjoin all heavier replies to H.

The final step spans everything required since every skipped marginal
stays zero. Comparisons of a label with itself are free. Even a bad D
terminates since eventually b exceeds every function value.

Suppose K ≤ mD. At depth j at most K/b centres descend. Thus the
expected sum of side sizes m_j at depth j is at most 3m/2^j.
The first two steps cost O(m_j log₂(2+b)) conditionally, using
Q ≤ m_j b² and at most m_j b centre comparisons.

For the return graph fix a surviving centre and condition just
before thinning. Put U = T ∩ P_x and V = T' ∩ U. The returned H
spans V. An error needs y ∈ U outside V with positive marginal over
V. Flipping y's coin pairs precisely these events with y being
essential in the sampled set, meaning its removal lowers the value.
At most f_x(V) members are essential, since deleting them successively
costs at least one apiece by diminishing returns. Thus expected errors
over all centres at this level are at most K. This argument is
independent of which spanning sets the child returns.

By Jensen the return graph costs O(F(3m/2^j,K)) in expectation.
Summing both bills gives O(m log₂(2+D)). For unknown K try D = 2^(2^i)
for i = 0,1,… with fresh coins and a comparison limit C m 2^i per
attempt. For a sufficiently large absolute C, once mD ≥ K each attempt
fails to finish with probability at most 1/4 by Markov. The geometric
tail and the sum through the first good guess give the claimed bound.

## From occurrence count to rank

Take any restriction-closed class of matroids on occurrences of n
weight labels, with a solver costing expected O(F(n,L)) for length L.
Then it also has an expected **O(F(n,r))** solver for rank r, even
with unbounded multiplicities.

Recursively solve a fair sample of whole labels. Apply the
[individual occurrence filter](OCCURRENCE_FILTER.md#2-how-a-label-uses-the-lemma)
with the spanning theorem above. Its K has expectation at most r.
It retains every true winner and expected length at most 2r. Invoke
the length solver on the retained restriction. Conditional on entry
with u labels both bills together are O(F(u,r)) by Jensen. Sum over
the common thinning as above, stopping at one label. The same analysis
pays for all filters even if no suitable length solver is known.

[Laminar quotas](LABEL_LAMINAR.md) meet the length hypothesis.
For arbitrary matroids that hypothesis already includes the open
linear comparison problem by taking one occurrence per label.

[Lean](../../LinearMatroid/SharedQuota.lean) checks the arbitrary-jump moment
bounds and truncation test. [OccurrenceFilter.lost](../../LinearMatroid/OccurrenceFilter.lean)
checks the essential-element inequality. The algorithms and expected
cost composition here are written proofs.

[Jump histograms](JUMP_HISTOGRAM.md) give an alternative for ordered
jumps when only the realised lists are short.
