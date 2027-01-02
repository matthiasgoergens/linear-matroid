# Recovering distinct extrema behind unknown blockers

[Common pivots](COMMON_PIVOT.md) remove the logarithmic deletion penalty for two-sided equality. For one-sided requests see also [transversal nomination](../certificates/TRANSVERSAL_NOMINATION.md).

The [flat vote](FLAT_VOTES.md) can stall because a few keys dominate
many requests. Looking at any fixed number of runners-up still misses
answers behind a growing common prefix. We can compete with **unknown
deletions** without listing that prefix for each request.

## The comparison problem

Take m keys and m requests. Each request has a public subset for a
minimum and another for a maximum. A one-sided version asks only for
maxima. Delete keys globally, with separate sets for the two sides.
A request succeeds at key y if both remaining answers exist and equal
y (in the one-sided version just take the answer). All orders are
strict. A packing consists of successful requests with distinct answers.
Allow any additional public hereditary constraint on the set of
(request, answer) pairs.

For deletions E let H(E) be maximum packing size. Count a key deleted
on both sides twice. We return deletions and a certified packing of
score at least zero, scored by size minus deletion count. Unweighted
search, including search over packings, is free.

**Theorem.** For any fixed ε > 0, with expected O_ε(m) comparisons on
each order the expected score is at least

    m − 3(m−H(D)) − O(|D| log₂(2m)) − εm

for every benchmark D. Neither D nor its size is supplied. In particular
a packing missing o(m) requests behind o(m/log m) deletions yields
expected score at least (1−ε)m for all sufficiently large m, by using
half the accuracy parameter.

**Application to arbitrary matroids.** Specify m pairs of flats H_i,K_i
as in [flat votes](FLAT_VOTES.md#a-test-on-arbitrary-matroids).
Ask for the minimum outside H_i and maximum outside K_i on the anchors.
Require the packing to admit distinct outsiders x_i outside both their
flats and inside both flats of every other selected pair. This condition
is hereditary. Compare each assigned outsider with its common answer.
In the two local scans temporarily remove the respective deleted anchors.
Each cheap reply wins forward and each dear reply wins backward.
Restoring anchors costs at most the number removed in each scan.
Thus score greater than 2k decides the duel, with certainty. When the
expected score exceeds 2k by Ω(m), independent repetitions take expected
linear comparisons because scores are at most m. The graph construction
uses the one-sided version, with the answer itself selecting the source.

## 1. A small sorted set of possible answers

Sample s = ceil(m/log₂(2m)) requests uniformly without replacement.
For each side build the transversal matroid on keys. Independence
means matchability to distinct sampled requests incident to those keys.
Compute its greedy basis W in the relevant order (dearest first for
maxima). Its rank is at most s. The [rank bound](../repair/ROOT_REPAIR.md)
with zero forecast costs expected O(m) since L²s = O(m) there.
Sort W in O(m) comparisons. Use separate bases on the two sides.

Fix one full benchmark packing of size h = H(D), and let t count
sampled requests outside it. On either side, in the greedy scan
*without* that side's deleted keys, each sampled benchmark answer
wins. Its request has no earlier incident key, so any matching of
earlier winners can be extended by assigning the answer to this
request. Restoring deleted keys cannot promote old losers. The rank
does not decrease, so at most one old winner is lost per restored key.
Since answers are distinct, across both sides at least

    s − t − d,       d = |D|,

benchmark pairs survive in their respective W sets. This argument
does not require the matchings used by the transversal scans to agree.

## 2. Certifying a sample packing without knowing D

Enumerate records choosing a subset of sampled requests and a deletion
subset of each W. Evaluate the extrema inside the remaining W sets by
the known orders. Keep records giving a legal packing. There are at
most 2^{3s} records, including the empty choice. The surviving benchmark
pairs from step 1 give such a record by deleting D inside each W.

For each outside key on each side the record asks one question.
Does it beat any proposed answer of a selected request it touches?
Use the weakest such answer, or abstain if there is none. The targets
for this key belong to one sorted W. Thus the [sparse forecast
lemma](../certificates/SPARSE_COVER.md#the-probe-lemma) applies to at
most 2m rows, with the two orientations treated separately in the same
menu. For fixed positive integer a it uses O(2^a m) comparisons,
simultaneously ensuring

    a · unresolved ≤ 9s + 1 + confirmed violations

for every record. Delete all confirmed and unresolved outside keys on
their respective sides. Every recorded answer is now correct on the
full surviving key set. Choose the record of highest certified score,
including the option of returning nothing with no deletions.

For the benchmark record every confirmed violation belongs to D.
Its inside deletions and confirmed violations together cost at most d.
Write E for the returned deletions, e = |E| and q for its sample
packing size. We have

    s + e ≤ q + t + 2d + u,       u = (9s+1+d)/a.                 (1)

This permits discarding some keys that are perfectly good. We need
no guarantee of finding the identities of the original blockers.

## 3. Why the sample generalises

Recompute the full extrema after E using [batched set maxima](../../THEORY.md#verification-and-sampling)
and choose a largest allowed packing. Return score P = max(0,H(E)−e).
The tempting union bound over possible E would pay for choosing
exceptional keys from all m keys. We need only subsets of D.

Call a benchmark request obstructed if on either side a key in D
on that side, still present after E, beats its benchmark answer in
the request. The obstructed set depends only on which of the d
benchmark deletions remain present. Let B count these requests and
b count those in the sample.

* At an obstructed request any new common answer belongs to D on
  at least one side. Otherwise it could not beat the surviving
  obstruction. Distinctness gives q + b ≤ s + d.
* Every unobstructed benchmark pair survives except when E deletes
  its answer on some side. At most e pairs are lost that way.
  Heredity therefore gives h ≤ P + B + 2e.

For each fixed obstruction set with mean sample count μ = sB/m,
the hypergeometric lower tail gives Pr[b < μ/2] ≤ exp(−μ/8).
For instance the mean product of s distinct population entries
exp(−1_obstructed) is at most the s-th power of their arithmetic
mean by Maclaurin's inequality. Apply Markov to exp(−b), using
1/2−exp(−1) > 1/8.
Taking a union bound over at most 2^d sets gives

    Pr[max_sets (μ−2b) > z] ≤ min(1, 2^d exp(−z/8))    for z ≥ 0.

The positive part Z of this maximum has expectation at most
8(d ln 2 + 1). In particular sB ≤ m(2b+Z) for the chosen record,
even though it depends on the sample and comparison outcomes.

Combining with (1) and s ≤ m gives

    s(h−P) ≤ m(2t + 6d + 2u + Z).

Now E[t] = s(m−h)/m. Take a large enough constant a and absorb
O(m/s) in εm for large m. For bounded remaining sizes sort and
optimise directly. This proves the theorem.

## Limits and checks

The guarantee needs a large packing after sparse deletions. It does
not show that every matroid has a suitable public family of flat pairs.
The factor three on missing requests comes from charging all of them
as possible sample obstructions in addition to their original loss.

[Lean](../../LinearMatroid/BlockerSample.lean) proves the private
matching extension, the obstruction and survival implications and the
scaled transfer inequality. The [probe accounting](../../LinearMatroid/SparseCover.lean)
is separate. The algorithm, transversal greedy argument and sampling
tail are written proofs.

The [small-instance check](../../scripts/check_blocker_sample.py)
implements the two transversal greedy scans, record enumeration and
weighted probes. It checks certification and the deterministic
inequalities against every pair of deletion sets on five keys.
It uses full sorting in place of the low-rank comparison algorithm
and tests distinctness without extra packing restrictions.
