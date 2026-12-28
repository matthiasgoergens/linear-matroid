# Free reports midway through a comparison search

A test following a long comparison path may discover *which* matroid
minor or exchange graph to inspect only at the end of that path.
The [posterior game](POSTERIOR_GAME.md) gave it a report up front.
Here it can ask for reports **between** arbitrary comparison steps,
choosing each request from everything it has learned so far.

The new bound holds simultaneously for **every pair surviving a
single run**. There is no prior on orders. We need pointwise batch
cost bounds for the reports.

## Statement

Fix a finite distribution of tests on n ≥ 1 keys. A test is an
adaptive tree. In addition to ordinary comparisons it can make at
most k requests on each path from a menu of deterministic reports.
One can mix menus. Assume any m ≥ 1 fixed requests can be answered
jointly and exactly on every order in expected

    C n log₂(2 + mD/n)                                         (1)

comparisons, D ≥ 1. Examples are [closures](../batches/CLOSURE_SPAN.md)
of legal length at most D, [capped corrections](../batches/CAPPED_BATCH.md)
with total squared caps (including the extra one) at most D, or
[matching reports](../batches/RECTANGLE_SPAN.md) of dimension at most
D. Use the returned values, excluding random certificates.

For orders P,Q say a test wins inside B if it receives different
replies somewhere and every **ordinary** comparison through the first
difference lies in B. The split itself may be on a report. B is a
set of unordered comparison queries. The test does not see it.

**Compiler theorem.** For d a nonnegative integer and 0 < ε ≤ 1,
one learner uses on each order at most d ordinary ticket comparisons
and an additional expected

    O(k n log₂(2 + D/ε))

comparisons. For every completed run, simultaneously for every pair
P,Q consistent with the transcript and every B,

    Pr_test[win inside B] ≤ |B|/(d+1) + k ε.                    (2)

The cost can be random. Inequality (2) has no failure probability.
We even allow B to be chosen in hindsight after seeing both orders.
It must be the same set across the distribution of tests in (2).
Everything except key comparisons is free.

## A short list that works for all triples

Give the report menu any probability measure μ. There exists a list
of at most

    m = ceil(K n log₂(2 + D/ε) / ε)

entries such that any three orders agreeing on their replies to this
list give identical replies to a fresh μ-request except on mass ≤ ε.
Here K depends only on C. There is no limit on the menu size.

First, on any fixed list of l reports there are at most

    2^[C n log₂(2 + lD/n)]

different reply vectors. Put the uniform prior on one representative
order per vector. The entropy of the vector lower bounds the expected
length of a correct binary decision tree by prefix coding. Average
over the independent coins and apply (1).

Draw two independent m-lists. If the first misses the disagreement
set of any triple of mass above ε, fix one such triple based on the
first list alone. With probability at least 1/2 the second hits it
at least mε/2 times, by the binomial variance bound for mε ≥ 8.
On the other hand, condition on the combined sample and randomly split
its positions in half. There are at most

    2^[3 C n log₂(2 + 2mD/n)]

disagreement patterns on these positions by the preceding count.
For any pattern with at least mε/2 marked positions, the chance of
sending all marks to the second half is at most 2^(−mε/2), by drawing
without replacement. Twice the product is below one for K sufficiently
large since log₂(2 + 2mD/n) = O((1+log₂ K) log₂(2 + D/ε)).
This proves existence. Exhaustive search for a list is free.

The third order will supply guessed replies for **all** waiting tests
at once. This is why one ε pays for both real orders.

## One ticket per test, regardless of the number of pauses

Start with rational masses and expand into L equally weighted clients,
repeating the list as needed. Put b = floor(L/(d+1))+1. Keep a table
of paid comparisons and a credit counter for each comparison, initially
empty and zero. In each wave advance each live client until it stops,
asks for a report or reaches an ordinary comparison outside the table.

* A finished client leaves.
* At the first missing comparison give it one credit and **retire
  the client**, even if this funds the comparison. On reaching b
  credits, ask that comparison and enter the reply in the table.
* A client requesting a report waits. At the end of the wave use
  the short list above for the empirical distribution of waiting
  requests. Execute just that list by (1). Pick any single order
  consistent with the observed answers and give **every** waiting
  client its reply according to that order. Continue in a new wave.

The table is persistent. Report computations may be kept entirely
separate. There are at most k batches and one final ordinary wave.
There are at most L credits, hence at most floor(L/b) ≤ d paid
comparisons. Each batch has the claimed cost by (1) with fresh coins.

Fix P,Q consistent with the completed run. At any wave at most an
ε fraction of the waiting clients received a reply wrong on either
order by the triple property. Charge these clients, at most kεL in
all. Follow any remaining winning client. Every simulated reply so
far is common and correct. It must have been retired on a missing
comparison at or before the split. Otherwise the split would have
been a common table entry or a correctly guessed common report.
Its one credit therefore lies in B. There are at most b|B| such
clients **over all waves together**.

Divide by L. Approximate real probabilities by rational ones and let
L grow. More explicitly, there are only finitely many pair/set events.
If any violate (2), choose the approximation error in total variation
plus binom(n,2)/L smaller than the least positive violation. The
finite simulation then rules out every such violation. No limit of
random algorithms is needed.

[InterleavedGame.lean](../../LinearMatroid/InterleavedGame.lean)
defines the adaptive programs, their execution up to a pause, and
a trace allowing arbitrary scheduling, retirement and guesses.
Theorem `interleaved` proves the paid cost and the pointwise bound
by b|B| plus the actual number of erroneous report occurrences.
The short-list construction and expected costs are written proofs.

## A concrete matroid target

Minimise with public tie breaking. Give each test its own comparison
search and allow it to propose an oriented bipartite graph halfway
through. The report checks **every** proposed vertex cover with at
most t vertices on each shore for the graph of wrong comparisons.
This is one [rectangle report](../batches/RECTANGLE_SPAN.md) with
D = (t+1)². The test need know neither which proposals were wrong
nor the identity of any cover.

Fix P and a rival Q and take a [feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching)
J from the optimum on P to its displaced outsiders. Suppose a test
on P reaches such a graph using comparisons in B and the following
hold.

* On P some allowed cover contains all violations in the sense that
  every violated edge has at least one endpoint in the cover.
* The graph proposes, in their P direction, more than 2t edges of J.

Then the test wins. Either it split earlier or it proposed the same
graph on Q. One of the disjoint reversed edges avoids the cover,
so this particular cover bit differs. It suffices to catch **one**
reversed edge avoiding a witness cover. In particular a test can be
right on just one local region with arbitrarily many errors there
concentrated on a few unknown vertices. Outside its proposed graph
it has no obligations. With public shore matroids one can instead
cover the errors by two flats and catch an edge outside both.

If for each pair at distance above n/96 such tests have constant
mass δ, with |B| ≤ C₀ n common to those tests, and k,t constant,
take kε ≤ δ/4 and d ≥ 4 C₀ n/δ. The compiler leaves diameter at most
n/96, so any compatible basis works as a prediction. A uniform such
construction on all minors gives [exact expected linear optimisation](../repair/PREDICT.md).
Equivalently one may fix the allowed sets first and design a single
successful test against each distribution on far pairs, using finite
minimax. This remains a sufficient condition. We do not yet know
how to find the required graphs for arbitrary matroids.
