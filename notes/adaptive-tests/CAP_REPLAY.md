# The sampled overflow witnesses still need adaptation across requests

The [earlier obstruction](CAP_BARRIER.md) allowed specific ordered
lists on overflow. Here we use the **actual sampled certificates**
from [capped batch correction](../batches/CAPPED_BATCH.md), including the two
completion solves. The proof also gives a limit on short adaptive
sequences of matroid queries.

## Model and conclusions

Prepare a list of requests before seeing prices. A request specifies
any matroid on a subset of the keys, a basis B and a cap t. Sample
the common keys repeatedly at rate one half, independently of the
list. Use level zero for the full set, and at each level contract
absent rows and delete absent outsiders. Stop at the empty sample.
Full repeats are allowed. Reveal the entire sampling tape.

* If the full optimum misses at most t rows, return it.
* Otherwise reveal the **deepest** level with more than t misses
  and its entire free optimum. Pick any t+1 losing rows and t+1
  winning outsiders there, using a rule fixed before seeing prices
  that can use this local answer and the coins. Reveal both full
  completion answers of CAPPED_BATCH. These include t+1 certified
  global winners and t+1 certified global losers of the request.

Each request is processed separately given the common coins. The
decoder may combine all reports arbitrarily. It cannot inspect the
comparison trace or use one report to choose another request's
witnesses.

**Theorem.** On the binary two-basis family below, predicting a
rank-sized set with at most n/96 expected misses on every input
requires

    E Σ (1+t)² = Ω(n log n).

With all caps below a sufficiently small constant times log n, the
required number of requests is Ω(n^(1+δ)) for some absolute δ > 0.
These are budget lower bounds. The algorithm to implement a batch
may already have learned more than the reports reveal.

The main tool is a second result. A single adaptive sequence of
ordinary capped queries of total **Σ (1+t) ≤ c log n** has probability
at most n^(−1/2) of noticing *any* individual middle-pair flip on
the distribution below, for small enough absolute c and large n.
An ordinary capped query returns the optimum or just overflow.
This result permits the matroid and reference to change after each
reply. The order of magnitude is tight for constant detection
probability. O(log n) comparisons learn the shift, after which
one comparison of a designated pair detects a flip whenever both
targets are middle. Each comparison is a cap-zero rank-one query.

## 1. Replaying a capped answer

Use the [padded translation](CAP_BARRIER.md#hide-the-relevant-comparisons)
with r = 3^k, n = 12r. Choose the middle block order uniformly at
random, independently of the fair orientations. Fix a deterministic
adaptive tester by fixing its private coins. It does not get the
shift or padding.

To replay a request, among improving fundamental exchanges take
the cheapest incoming outsider x, breaking ties by the **dearest**
exchangeable row b. This is a reciprocal improving pivot. Indeed
a cheaper neighbour of b would also improve. The cocircuit minimum
wins and the circuit maximum loses. Contract x, delete b and continue
with the remaining rows. This preserves all other optimum bits and
reduces the number of misses by exactly one. No improving exchange
means the remaining reference is optimal. Thus t+1 attempts suffice,
including a final unsuccessful attempt or an overflow. This is a
description of the answer for analysis only.

Fix the padding and replace the middle blocks by one order of
individual middle targets, common to all shifts. At a pivot step
list all feasible exchange pairs in replay priority order using two
possible slots for each selector, one per auxiliary group. Omit
nonimproving slot pairs. The first present pair is the answer, with
a final always-present stop slot. Each presence test has degree at
most four in the shift over the field of three elements, a product
of at most two [quadratic selector indicators](CAP_BARRIER.md#a-common-contraction-for-all-remaining-shifts)
(the formula is 1−(j+s·d)² for an early selector, its complement
for a late one). With q attempts in total there are at most

    binom(k+4q,4q)

reachable leaves. Indeed order the leaves lexicographically by slot
choice. Each leaf's product of chosen indicators is one at a shift
reaching it and zero at every later leaf's shift, by the first
divergence. The products are independent in the space of polynomials
of degree at most 4q. This is [triangular evaluation](HIDDEN_EXTREMA.md#count-complete-paths-at-once).
The adaptive tester only sees capped answers, so its entire path
is determined by the replay leaf.

## 2. Returning to the paired order

For each possible request of the tester there is a list of
polylog(n) middle labels, determined by the padding and the request
alone, such that for **every shift** the answer depends on the
middle only through the order on this list. This holds simultaneously
except on a padding event of probability at most n^(−3).

Here are the tail details. There are at most n^O(q+1) possible
requests by the pivot replay tree (polynomial branching per step).
For a fixed request repeat the [marking proof](CAP_BARRIER.md#the-rank-seen-through-the-middle)
with K = ceil(log₂³ n). When both full ranks exceed K, overflow is
forced by the padding except with probability at most
2r · 2^q exp(−K/32). For the other shifts the common contractions
in the two polarities have projected ranks at most hK, h = O(log² n).
The probability that one marked list exceeds m = ceil(log₂⁷ n)
is at most 2^(hK) (7/8)^m. Indeed m trials in the quarter-sample
scan would then have had at most hK successes. Apply the generating
function at 1/2. The union bound over the whole tester gives the
claim. Use the union of the two marked lists per request.

For clarity, at the small ranks **every** middle winner outside
the reference and every middle loser inside it is marked regardless
of middle order. Thus swapping adjacent middle labels with at least
one unmarked cannot change the optimum. A change would switch the
two memberships, requiring both marked. Such swaps connect all orders
agreeing on the list. At the large ranks the answer is constant.

Track the union of lists along the simulated path, stopping for
analysis as soon as two tracked middle labels belong to one pair.
For each shift the probability of such a collision agrees in the
individual and block simulations. Before the first collision the
labels seen so far are in distinct blocks, with uniform relative
order in both experiments. The event of reaching a particular path
prefix depends only on that relative order. Whether adding the next
list causes the first collision is determined before it is read.
Without collision no single orientation flip changes any answer,
by induction along the path.

For fixed individual order each leaf tracks at most 2mq labels,
so at most (2mq)² shifts can cause a collision there. Each target
pair determines at most one shift. Averaging over shifts gives

    n^(−3) + binom(k+4q,4q) (2mq)² / r.

For q ≤ c log n with c sufficiently small the binomial is at most
r^(1/4), by binom(a,b) ≤ (ea/b)^b and x log(1/x) → 0. This proves
the short sequence bound.

## 3. Charge flips at the stopping level

Fix the input and the tape of a sampled request. Let J be the
deepest overflow, or zero for a successful request. Let v be the
miss count at J. Associate a set of labels with the report:

* the 2v local discrepancies at J,
* on overflow, the t+1 free winners of the contraction completion
  and the t+1 excluded rows of the restriction completion.

If flipping a complete middle pair changes this report, the pair
touches the associated set on **at least one** of its orientations.
If the stopping levels differ, at the deeper level the two miss
counts are on opposite sides of t. Only the flipped labels could
change, so a discrepancy is present there on the overflowing side.
The same reasoning applies to a success versus overflow at level
zero. For equal levels and differing local answers, charge any
changed discrepancy. Otherwise both completion problems are fixed
and a changed answer touches its short list.

Since the pairs are disjoint, the number charged to this orientation
is at most 2v + 2(t+1). On averaging we can pay twice this amount,
by symmetry of each fair bit. This argument does not charge every
flip to the orientation on which we first observed it.

Write L = ceil(6 log₂ n). The chance that any key survives through
level L is at most n 2^(−L), costing at most O(n^(−4)) in expected
flip count even if we charge every pair. At a level with a misses,
the chance the next has at most t is at most 2^t (7/8)^a, by
[two-sided thinning](../batches/CAPPED_BATCH.md#why-a-false-negative-is-affordable).
Consequently for u ≥ 16(t+1), the expected number of charges on
orientations with v ≥ u is at most

    O(n^(−4) + L sup_{a ≥ u} (a+t+1) 2^t (7/8)^a)
      = O(n^(−4) + L exp(−Ω(u))).

We condition on the current sample, never on its future. In
particular when t+1 ≥ c' log n for any fixed c' > 0 the expected
number of sensitive pairs is O(t+1), hence O((t+1)²/log n).

## 4. Small caps

Take u = floor(c log n / 5) and t+1 ≤ u/16. When both orientations
stop at the same level with both counts at least u, charge by
Section 3 for expected cost n^(−Ω(1)) per request. For all other
flips use the following argument.

For each level j < L use a separate short tester. Query the sampled
problem with cap u and, if its answer is available and has more
than t misses, make the two completion queries with cap t+1.
Their ranks or coranks are t+1, so these replies are exact. This
uses at most u+1+2(t+2) attempts. Fix the sampling tape before
applying Section 2, so each of these is a legitimate tester.

If the two stopping levels differ, inspect the deeper one. Its
overflow has at most t+1 misses since the other orientation has at
most t there. Thus its short tester detects the flip, regardless
of the miss count on the shallower side. If the levels agree and
either count is below u, both counts are at most u by the single
swap rule, and the corresponding short tester again detects it.
These arguments include success at level zero. Such flips can
be charged on one of their orientations to a local discrepancy or
completion label of the detecting tester, at most 2u+2(t+1) labels
per tester. By fair-bit symmetry and Section 2 their expected total
is O(L(u+1)n^(−1/2)), plus the negligible tape tail. Together with
the case of equal levels and both counts at least u this is
n^(−Ω(1)) per small request.

## 5. From sensitive pairs to predictions

On each tape and input count the complete middle pairs whose
individual flip changes at least one report. On every insensitive
pair the decoder has the same prediction in both orientations,
so its expected symmetric difference there is one conditional on
the other bits and insensitivity. A uniform shift gives r/2 complete
middle pairs in expectation. At most n/96 expected misses allow
symmetric difference only r/4, so at least r/4 pairs must be
sensitive in expectation. Sum the per-request bounds. No independence
between requests is required.

The proof above is mathematical. [Lean](../../LinearMatroid/CapReplay.lean)
checks the deeper-level implication, the disjoint charge count and
some arithmetic. [Earlier Lean lemmas](../../LinearMatroid/HiddenExtrema.lean)
cover triangular evaluation. The [test](../../scripts/check_cap_replay.py) compares
pivot replay to greedy and checks two-orientation charging for
sampled answers and both completions.
