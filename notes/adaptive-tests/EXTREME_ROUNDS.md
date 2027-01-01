# Parallel filters have a sharp round bound even on binary matroids

How much does adapting the [reference basis](../sampling/FILTER_HITS.md)
help? Consider an oracle that keeps only answer sets. On some binary
matroids even a polynomial number of reference bases per round needs
Ω(n/log n) rounds to beat a blind guess by any fixed fraction, on a
uniform random weight order. Conversely n bases per round suffice in
O(n/log n) rounds on **every** matroid and order.

Here is a more precise tradeoff. Minimise in a strict order. Contract
certified winners and delete certified losers as desired. In one round
choose up to q ≥ 1 probes in parallel on this residual matroid. Each
probe chooses one of

* a restriction of nullity at most h, asking for the minimum basis,
* the same in the dual with order reversed.

Here h ≥ 1. Allow the answers for **every subset** of each chosen
restriction too. Equivalently we get every circuit maximum there,
or every cocircuit minimum in the dual case. Indeed greedy rejects
exactly the maxima of contained circuits. With h = 1 this is just
one extremum per probe, with a free choice of polarity.

**Worst-case rounds for exact optimisation, even allowing randomisation
and counting in expectation, are**

    Θ(1 + n / (h + log₂(q+1))).

The lower bound holds already for binary matroids under random order.
For the upper bound even the single answer per probe suffices. There
is no bound on structural computation. We never see internal comparisons.
In particular this is no lower bound against linear comparisons.

## A batch that forces many different answers

On N remaining labels choose the polarity with rank r ≤ N/2.
All restriction losers are permanently settled by their circuit
witnesses. One query on r + min(h,N−r) labels settles min(h,N−r)
of them. If h ≥ N−r this solves the residual instance outright.

For parallelism put b = min(N, floor(log₂ q)). For b ≥ 1 partition
into b blocks of size at most s = ceil(N/b). For every dependent union of blocks
query **one circuit** contained in that union.
This takes at most 2^b queries, all chosen before seeing the answers.
If there are a distinct replies, remove the blocks containing them.
At most a·s labels disappear. The remaining union
has size at most r, since otherwise we queried a circuit in it and
its answer would still be there. Thus

    a ≥ (N−r)/s ≥ b/4.

[Lean](../../LinearMatroid/ExtremeRounds.lean) enumerates the masks
and proves their count and the inequality N ≤ r + a·s for any list
covering the replies. Use whichever batch gives the better bound.
When b = N every circuit is among the queries (a circuit is its own
only contained circuit), so the answer is complete. Otherwise each
unfinished round removes Ω(h + log₂(q+1)) labels. This proves the upper
bound, including q = 1.

For a reference-basis oracle returning all fundamental extrema,
extend a circuit minus one label to a basis. The omitted label has
exactly that fundamental circuit. Use complementation for dual calls.
Hence the block construction works with q reference bases too.

## One fixed binary example for all budgets

Take n = 2r large. We can fix a binary r by n matrix of rank r with

1. girth and cogirth greater than n/32,
2. every r-subset of columns of rank at least r−d, d = ceil(2√n).

For independent fair entries, a specified nonzero column dependence
has probability 2^(−r). Each nonzero row combination is a uniform
n-bit vector, including the possibility of zero. The two failure
probabilities for the distance and full rank tests together are at most

    2 · 2^(−r) Σ_{j≤n/32} binom(n,j) = o(1),

by the binomial bound (32e)^(n/32) on the sum. For fixed r columns
a left kernel of dimension at least d contains a d-dimensional subspace.
There are at most 2^(rd−d(d−1)) choices, counting ordered independent
generators and dividing by at least (2^(d−1))^d bases per space. Each
is annihilated with probability 2^(−rd). Union bound over ≤ 2^n choices
of columns. This proves existence. In particular the optimum differs
from the cheapest half in at most 2d labels by greedy.

## What the transcript can learn

Draw the order uniformly. In addition to the probes allow ordinary
comparisons. Even allow each probe to start from the residual and
perform its own arbitrary deletions and contractions of up to n/128
labels **per probe**, before choosing its restriction and polarity.
Such extra replies need not certify membership.

Privately expose identities at positions, keeping a uniform bijection
between the remaining labels and positions. For an ordinary comparison
expose its endpoints' positions. Stop the analysis when the exposure
count Z reaches floor(n/128). Before stopping, every unexposed label
could occupy the earliest vacant position or the latest. By girth and
cogirth these imply opposite memberships. So every label removed from
the residual by sound certification has already been exposed.

Every queried circuit has at least n/64 unexposed labels. Indeed a
circuit after contraction lifts to a circuit by adjoining some of the
contracted labels (extend an independent proper subset with a basis
of the contracted set and insert the missing element). Deletions
preserve circuits. Discount all exposed labels and the probe's extra
removals just once each. The same applies dually.

There are at most 2^h circuits in a probe since each circuit is the
support of a nonzero binary kernel vector. For all maximum queries,
scan still hidden positions from the dear end until each requested
circuit has a fresh hit. Do likewise from the cheap end for minima,
using the same initial hidden permutation and reusing exposed positions.
A fresh hit ensures the extremum is known, possibly at an already
exposed position. Only revealed information determines when to stop,
so uniformity persists. Truncate at the exposure cap even mid-round.

For either end, conditional on round entry, the chance of needing
more than t positions is bounded by

    min(1, q · 2^h · (1−1/64)^t).

This follows by sampling without replacement and a union bound.
Summing the geometric tail after its first term below one gives
O(h + log₂(q+1)) expected exposures. Thus for adaptive budgets

    E Z ≤ 2 E comparisons + O(E Σ_rounds (h + log₂(q+1))).

On completion before the cap, for any prediction the expected number
of disagreements with the cheapest half is at least n/2−Z. Indeed
each hidden label has the same chance of being in that half and each
half has at least n/2−Z vacant positions. Subtract 2d for the actual
basis. On capped histories use zero. Together these give expected
symmetric difference at least

    n/2 − 2d − 128 E Z

for large n. Hence any fixed fractional improvement over n/2 forces
linear expected expenditure in the preceding inequality. Exact solving
also requires a first round without ordinary comparisons.

## Consequences and limits

* A reference basis supplies at most n individual extrema. Substitute
  h = 1 and nq for q in the lower bound. This matches the block upper
  bound for q = n and more generally q ≥ n^c for fixed c > 0.
  For **one** reference basis on binary matroids a gap remains between
  Ω(n/log n) and O(n). [Lifted pairs](PAIR_ORACLE.md) give Ω(n)
  outside the binary class.
* Giving every augmentation by up to b outsiders of a chosen nullity-h
  set costs at most an extra b + log₂ Σ_{i≤b} binom(n,i) in the
  exposure bound per round. Each augmentation increases nullity by
  at most b. This includes arbitrary subsets after augmentation.
* With o(n) expenditure the same proof rules out certifying a linear
  fraction in expectation. Before the cap only exposed labels are
  certifiable, and the probability of reaching the cap is o(1).
* The obstruction concerns what persists **between rounds**. On these
  very examples a single ordinary median selection gives an O(√n)-error
  prediction on every order. This suggests keeping information about
  intermediate ranks when implementing [pure filters](../sampling/FILTER_ORDERS.md).

The probability argument and matroid reductions above are on paper.
The Lean result covers the deterministic block counting argument.
