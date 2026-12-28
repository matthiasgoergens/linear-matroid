# Share comparisons among labels whose membership is still in doubt

[Integer tickets](PREFIX_GAME.md) give an executable Lean compiler,
an exact game for deterministic depth and an approximation bound
requiring just one endpoint per exchange.

Suppose each label has its own search procedure. Two searches may
ask the same question at quite different times. Can we stop them at
different depths, paying once per distinct comparison, without knowing
which answers suffice? Yes, with an error term for unresolved membership.

We count weight comparisons only. Fix an initial transcript P and break
ties publicly. Let G be the actual minimum basis. A compatible basis
is the greedy answer on any total order extending the current transcript.
Enumerating these bases can be very expensive.

## A bound against prefixes chosen after seeing the input

Give each label a public finite comparison tree. A tree can query any
pair, can branch on its own answers, and need never query its own label.
Fix any random tapes first. In hindsight, mark a prefix of the realised
path in each tree, possibly empty. Write V for the number of **distinct
unordered comparisons** across those prefixes, excluding P.

Call a label ready when all its marked comparisons have been made.
Suppose at every stage the Hamming distance between any two compatible
bases, restricted to the ready labels, is at most c. Below we give
conditions for this that only mention the marked prefixes and G.

**Theorem.** For any positive rational T we can spend Q additional
comparisons and leave a family of compatible bases of diameter d with

    max(Q, T d) ≤ V + T c.

One run satisfies this simultaneously for every choice of marks and c.
In particular any remaining basis is a prediction with at most V/T + c
membership errors. The scheduler never sees the marks, V, G or c.

### Algorithm

1. Choose two compatible bases maximising their symmetric difference D
   in cardinality. Stop if they agree.
2. Replay each tree indexed by x in D using the public answers until
   the first unasked comparison. Give that comparison one unit of
   service per unit time on behalf of x. Finished trees idle.
3. Pool service by unordered pair. Whenever a pair has accumulated one
   unit, compare it and publish the answer. Handle simultaneous completions
   together. Keep all partial balances and return to step 1. Stop at time
   T, including completions at T.

This is a discrete algorithm. Jump directly to the next event by taking
the minimum remaining balance to completion divided by its positive
rate, capped at the remaining time. If all trees in D idle, jump to T.
There are at most n choose two comparison events. No weight arithmetic
is used.

### Proof

Count even idle service in W, the time integral of |D|. Each comparison
costs one unit and the diameter can only decrease. Thus Q ≤ W and
T d ≤ W, extending a solved run at rate zero.

Each unit from a label still short of its mark goes to a comparison
in the marked union. Indeed the first unknown question is on its true
path, and at least one question in the prefix is unknown. Such service
totals at most V, including partial balances. Ready labels in D contribute
at rate at most c. Hence W ≤ V + Tc. This proof works for any finite
answer set with binary coordinates.

For c = 0 we can dispense with the clock. Pick any label with ambiguous
membership and ask its next unknown question. Such a label cannot be
ready, so each query spends one of the V comparisons. To make this
an exact algorithm even without the promise, append all pairs to every
tree. It finishes within V whenever a zero-error benchmark exists.

## How to prove readiness for a matroid

Fix a single exceptional set S of k labels anywhere. For each label x
ask only that P and **its own** marked prefix force the true orientation
of every fundamental exchange at G touching x with neither endpoint
in S. Then c = 4k works.

Indeed compare G with any current compatible answer B. The
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
pairs G minus B with B minus G using exchanges at G reversed in the
order producing B. Every pair touching a ready label spends a distinct
member of S. Hence at most 2k ready labels differ from G. Apply this
twice. The same proof works if the pooled graph of uncovered edges has
matching number k. Edges left uncovered by either endpoint count.

Alternatively use the [saturating matching](../exchanges/EXCHANGE_SATURATION.md)
with G first. In this version require coverage of possible swaps under P
from an actual winner to an actual loser with the winner cheaper. Use
one criterion throughout. In either version a single exceptional label
may have neighbours in arbitrarily many different searches.

## Overlapping groups and unknown runs

Give each x a public group A(x) containing it. Identical groups share
one deterministic median partition procedure. In a group split into
equal halves up to rounding by linear selection, comparing to the pivot
as needed to certify that every left key precedes every right key.
Follow the child containing x, down to singletons. The procedure has
public tie breaking and identical query paths up to a split, so one
group pays at most once per visited node.

Suppose that outside S every fundamental exchange at G still unordered
by P has **both** endpoints in each endpoint's chosen group. In each
distinct group A, colour members by true membership in G, recolouring
members of S arbitrarily, even differently in different groups. In
weight order let r range over the lengths of maximal monochromatic runs.
Define

    C = sum over distinct A of ( |A| + sum over runs r of r log₂(|A|/r) ).

There is an exact deterministic O(C) comparison algorithm when S is
empty. In general the clock gives Q ≤ O(C) + 4kT and d ≤ O(C/T) + 4k.
Neither the colouring nor the runs are input.

To see this, mark each path just before its first monochromatic node.
Every required opposite-colour neighbour separated at a previous split,
so the exchange condition holds. For a group of size m, charge a constant
per member of each split node. A run of length r pays at most r per
level up to depth ceiling(log₂(m/r)). Thereafter only the two nodes
straddling its ends can charge it, at most twice ceiling(m/2^depth)
per level. Up to the last internal depth these terms sum to O(r).
Summing proves the bound. One can even stop at a mixed node containing
no required edge incident to the searching label.

For example take a public cover by bags and assign each label one bag
containing its unresolved exchange neighbours, with total distinct bag
size O(n). Bounded run entropy in each bag suffices for linear comparisons.
One large bag can contain a long cheap run of winners and a long expensive
run of losers, while other bags use some of its members as neighbours.
There is no requirement that the answer split into independent subproblems.

## Consequences and limitation

* Put H = 1 + log* n and T of order H log₂²(2H). Use the
  [general solver](FUTURE_TREES.md) with L of order H log₂(2H) in
  [single prediction repair](../repair/SAMPLE_POTENTIAL.md). With fresh
  repair coins the result is exact in expected O(n + V + Tk) comparisons
  after P, since repair costs O(n + T d). This bound adapts to the
  unknown prefixes on the actual input.
* For linear comparisons it would suffice on every minor to prepare
  streams in expected O(n) comparisons with E V ≤ a n and E c ≤ b n
  for absolute constants a and b < 5/32 on every input. Choose constant
  T so a/T + b < 5/32 and apply [thinned repair](../repair/THINNED_SQUARE.md).
  The exchange criterion suffices with E k ≤ δ n for fixed δ < 5/128.
* An arbitrary cheap certificate per order does **not** supply these
  trees. The next question of each search must be computable before
  seeing the unknown comparisons. For example asking all pairs in
  lexicographic order may bury the needed edges at the very end.
  What we avoid is having to identify good stopping depths or meet
  [forecast deadlines](../lower-bounds/FORECAST_DEADLINES.md).

## Checks

[Lean](../../LinearMatroid/DisagreementClock.lean) proves the ready-label
bound per side for possible swaps, the scaled service accounting and
the resulting transcript inequality. Multiply all durations by a common
denominator and list one charge per scaled unit of pending service.
The file also proves a cut bound on changes of winner counts for unions
of groups. The scheduling algorithm, median application and composition
with repair are written proofs. The [small checker](../../tools/check_disagreement_clock.py)
enumerates all orders on four binary examples, testing fixed streams,
shared balances, horizons and all exception sets with direct evidence.
