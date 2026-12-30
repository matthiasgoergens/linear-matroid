# How much can batches of unordered selections learn?

[Adaptive scans and rank partitions](SCAN_ROUNDS.md) can require Ω(n log⁽ᴿ⁾ n) charge in R rounds, even when one extra round of ordinary comparisons suffices at linear cost on the promise.

[Recursive translations](TRANSLATION_LIFT.md) give a polynomial overhead for any fixed number of batches at sufficiently small prediction error.

The [batched selection algorithm](../batches/BATCH_SELECTION.md) makes it
affordable to use a large family of overlapping uniform matroids.
Here is a limit on this approach to general basis optimisation.

A query chooses a multiset of labels, an end of the order and a
quota k. It returns the k extreme occurrences as a set, with public
ties within each label. Charge k, and only reveal the answers.
Ordinary comparisons cost one. Batches can depend on earlier answers.
The cost is **total quota**, even when queries share labels. It does
not count the internal comparisons of the batch solver.

## A single batch needs quadratic quota

On the binary matroids of [hidden translations](../adaptive-tests/SHIFT_PAIRS.md),
one batch needs Ω(n²) expected quota to predict a rank-sized set
missing at most n/96 winners in expectation on every order. Asking
every pair suffices. This result applies to unordered outputs even
with repeated labels and arbitrary postprocessing.

Recall n = 12r. A uniform shift selects 2r disjoint pairs of targets,
with 2r² distinct possible addresses across the r shifts. The other
labels appear before or after the targets as in the construction.
Give the pair blocks independent uniform times in [0,1] and order
by time. Each block has an independent fair orientation. The cheaper
member wins. Call a block middle if its time is in [1/4,3/4].

An address is exposed if reversing the corresponding block changes
an answer for its shift. Exposure is independent of the orientation
bits. At an unexposed block the expected symmetric difference is one.
Averaging over shifts, times and coins, at most r²/4 addresses in
expectation can be unexposed, since the symmetric difference is twice
the number of misses. Therefore at least 3r²/4 addresses in expectation
are both middle and exposed.

### A query pays for its middle exposures

Fix the query, reading block time backwards for a top-end request.
Truncate each label's multiplicity at k since excess copies can never
appear. Let l be its number of distinct targets and W their total
truncated multiplicity. Ignore l < 2. For a possible address with
both endpoints present let a,b be their multiplicities. Work in that
address's shift. Other queried targets occupy h ≥ (l−2)/2 blocks,
with positive masses at most 2k summing to W−a−b.

Expose which of these h blocks have time below 1/4. Let Y be the
mass of these early blocks and R the number of remaining blocks.
A middle exposure requires Y < k. Moreover

    Pr[Y < k] ≤ min(1,32k/W).

For W ≥ 16k the mean (W−a−b)/4 exceeds k by at least W/8,
and the variance is at most kW/2. Apply Chebyshev. For smaller
W the bound is trivial.

Conditional on these early flags and the distinguished block being
after 1/4, its insertion slot among the R remaining blocks is uniform,
even given their relative order. The number of requested occurrences
before the block strictly increases with the slot. To expose the bit
the cutoff must fall strictly inside its a+b occurrences, so at most
a+b slots work. Early auxiliary labels merely shift the cutoff.

The conditional expectation of 1{Y < k} given R is nondecreasing in
R, by coupling uniform subsets through a permutation. Since 1/(R+1)
decreases, the expected product is at most the product of expectations
(expand the product of differences on two independent copies).
Also E[1/(R+1)] ≤ 4/(3(h+1)) by the binomial formula with success
probability 3/4. Thus the probability of middle exposure is at most

    (a+b) · 32k/W · 4/(3(h+1)) ≤ 256k(a+b)/(3lW).

Over all possible addresses of this query the sum of a+b is at most
lW since no target pair repeats. A query therefore contributes O(k)
expected middle exposures. Union bound over the batch and average
over its coins. This proves the quadratic claim.

## Boundedly many batches

The [guarded cube](../adaptive-tests/GUARDED_CUBES.md) lower bounds continue to hold
with total selection quota replacing the number of extrema queries.
For fixed R ≥ 1, Ω(n log⁽ᴿ⁾ n) worst-input expected quota is necessary
for R batches on binary matroids supplied as two disjoint bases, for
either of the following objectives.

* Expose a fixed positive fraction of labels with bounded actual
  membership certificates.
* Predict a rank-sized set missing at most (1/8−δ)n winners in
  expectation for fixed 0 < δ < 1/8.

The first objective counts certificates relative to what the answers
imply on all completions. The hard distributions are the respective
ones from the guarded-cube proof. Only the query exposure bound changes.

### One boundary, even for a huge query

Before a batch, the exposed blocks are in known order. Counts per
block determine where the unordered cutoff falls. Only one surviving
parent can matter. A cutoff between blocks requires no discard.
In that parent let m be the number of distinct queried pairs. If k
or more are early guards in the requested direction, the query
needs no information about the children. Otherwise only the child
containing the cutoff can matter. Even this child need not be
discarded if it contains at most one queried pair, since the
within-pair order is fixed. Repeated occurrences cause no change.

For m distinct bit strings, at most m−1 coordinates suffice to
distinguish them when m is positive. Start with no coordinates and
add one separating a still identical pair until all are distinct.
If any two fall in the same child the random free coordinates must
hit this fixed list. The collision probability is at most
m dᵢ₊₁/dᵢ, even before removing guards.

For the number G of early guards, binomial with parameters m and ηᵢ,

    m Pr[G < k] ≤ k/ηᵢ.

Indeed the expected number of guards among the first min(m, position
of the kth guard) trials is at most k and equals ηᵢ times the expected
number of trials, since inspecting the next trial is independent of
its result. On G < k all m trials are inspected.

By independence of guards and splits the expected discard count
is at most k dᵢ₊₁/(ηᵢ dᵢ). This is even smaller than the coefficient
used in (1) of the guarded-cube proof times k. That proof's exposure
induction, rank argument, schedules and truncation therefore apply
unchanged, including the Ω(log* n) expected-round requirement for
linear expected quota.

This does not rule out a comparison algorithm sharing work across
queries of superlinear quota or reusing their internal comparisons.
[Lean](../../LinearMatroid/BatchSelection.lean) checks the distinguishing
coordinate lemma. The probability and lower-bound arguments are
written proofs.
