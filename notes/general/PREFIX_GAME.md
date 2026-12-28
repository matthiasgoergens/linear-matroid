# Deterministic comparison depth as a game on pairs of inputs

A proposed comparison algorithm usually has to handle every order by
itself. Here we can tailor a test to a distribution of *pairs* of
orders. It need only find one comparison on which they disagree.
There is a price for the comparisons leading up to that discovery.

We give an exact formula for deterministic depth and a compiler from
fractional tests to an ordinary comparison tree. This extends the
[disagreement clock](DISAGREEMENT_CLOCK.md). No basis guesses, continuous
time, or searches for maximally different answers are needed.

## The game

Let X be a finite set of Boolean oracles on a finite set of queries.
For strict orders the queries are unordered pairs of labels, with a
public convention for which direction means true. Specify a nonempty
relation F of pairs of distinct inputs we must separate. Let D be the
minimum worst-case number of queries needed to leave **no pair in F**
at the same leaf. With F meaning different answers this is ordinary
deterministic query complexity. We may also ask only to separate far
answers. Trim branches impossible on X for free.

1. Assign a nonempty set B(p,q) of allowed queries to each pair in F.
   The assignment is public. The realised set is hidden.
2. An adversary chooses a distribution on F.
3. Seeing the distribution, choose one deterministic adaptive test.
   Run it on p and q until the first different reply. Score
   1/|B(p,q)| if that happens and **every** query through that reply
   belongs to B(p,q). Otherwise score zero.

**Theorem.** The maximum over assignments of the minimum over
distributions of the maximum expected score is **exactly 1/D**.
Even requiring B(p,q) to depend only on p gives the same value.

One direction is immediate. Take an optimal tree. Give p the set of
queries on its path. The tree scores at least 1/D against every pair.

The other direction is useful for upper bounds. The adversary may
correlate the inputs arbitrarily. The responding test may specialise
in a small part of its distribution. It need never determine an
answer. Its depth on unsuccessful paths is irrelevant. The order
of the first two quantifiers matters.

For example take m independent parallel pairs, one winner per pair.
Give two different answers just the private pairs on which they differ.
The adversary can concentrate on single flips. Nevertheless against
every distribution there is a **single query** of expected score at
least 1/m, since the scores of all m queries sum to one on every input
pair. No one first query works against every adversary for these sets.
The game recovers depth m. For the lower bound, place the pairs in
fixed consecutive blocks so all m internal bits vary independently.

## Compile a mixture without sampling it

Give a positive integer b and a list of N tests, repetitions allowed.
Start with no answers and no credits. Process the list once in any order.

    for each test:
        follow its path using the answers already known
        if it finishes, continue
        give its first unanswered query one credit
        if that query now has b credits:
            ask it and store the reply

Each test gives **at most one credit**, even if the reply allows it
to continue. A query is asked once at most. Hence cost ≤ floor(N/b).

Fix p and any q agreeing on the paid replies. For any set B let
h(p,q,B) count tests separating this pair inside B as in the game.
Then simultaneously

    h(p,q,B) ≤ b |B|.                                           (1)

Indeed when each such test was processed, the two oracles agreed
on every answer available then. Its first unknown query was therefore
at or before the first disagreement, so its credit went into B.
Each query holds at most b credits. The set B may be chosen *after*
seeing the whole run.

This is a Hall condition. Give every separating test the set of
queries through its first disagreement. Survival implies one can
assign each such test to a member of its set with capacity b per
query. The actual credits exhibit the assignment. We need only
necessity.

### Rounding and exact depth

Fix any assignment. Finite minimax gives a distribution on tests
whose expected score on every pair is at least the game value v
for that assignment. The game is finite after removing repeated
queries on a path and suppressing unused branches. Repetitions can
only hurt. The payoffs are rational, so use a rational optimal
distribution and clear denominators to obtain a list of N tests.

If v > 1/D, repeat the list until there is an integer b with

    N/D < b < Nv.

For each required pair, h(p,q,B(p,q)) ≥ Nv |B(p,q)| > b |B(p,q)|.
By (1) it cannot survive. Yet floor(N/b) < D, a contradiction.
More generally, a score guarantee v > 1/(d+1) gives depth at most d.

The equivalent integer statement needs no minimax. Depth at most d
is equivalent to existence of b and a list with N < b(d+1) such
that for every required pair **some** B has h(p,q,B) > b|B|.
For the reverse construction take 2d+1 copies of the tree and b=2.
This also handles d=0 with an empty relation.

### Fractional prices

One may instead assign nonnegative prices of total one to queries
for each pair. Score the **minimum price** through the first different
reply, or zero on failure. The value is unchanged. Uniform prices
on B give the original game. Conversely for any surviving pair the
sum of test scores is at most b, since every separating test's credit
has price at least its score. The same rounding proof applies.
Equivalently integrate (1) over the upper level sets of the prices.

One useful consequence concerns *any* public law on adaptive tests.
With a deterministic budget d there is a transcript on each input
such that every surviving rival has, for every nonempty B,

    Pr[test separates inside B] ≤ |B| / (d+1).

Indeed take F to be all pairs violating that inequality for some B.
Choose one violating B per pair. If F is nonempty its minimum score
under this law strictly exceeds 1/(d+1) by finiteness. The depth
bound follows. The same transcript works against all prices by
integration. Only the queries are charged. Writing down the law,
expanding the test list and compiling the tree can be expensive.

## What this buys for arbitrary matroids

Minimise in a strict order and write G(p) for the greedy basis.
We can first perform a preparation and work separately inside each
transcript. Let F mean |G(p) − G(q)| > k. A leaf can return the
greedy basis of any compatible order, missing at most k true winners.
For k ≤ n/96, linear cost on every minor suffices for
[exact expected linear comparisons](../repair/PREDICT.md). The
characterisation above concerns deterministic separation. It does
not equate deterministic and randomised optimisation.

Here is a search target that only refers to one true order at a time.
Choose a public probability law on comparison tests. For each p and
each matching J of more than k fundamental exchanges at G(p), require
that for some B

    Pr[test on p asks an edge of J before leaving B] > |B|/(d+1).   (2)

The successful query itself must be in B. It also suffices to handle
just matchings arising from far rivals. For each far q take a
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching).
Every successful test either separates earlier or does so on the
matched edge. The preceding theorem gives d deterministic comparisons.
The same proof works with [possible swaps](../exchanges/EXCHANGE_COVER.md)
from actual winners to actual losers, oriented in increasing order.
In either version use public canonical names for the probes.

For instance a convenient sufficient condition for d = O(n) is that
for each J some subfamily of probability at least a fixed δ > 0
reaches J using a **union** of at most Cn distinct queries through
the respective first hits. Choose d with d+1 > Cn/δ. The subfamily
and union can both change with J. Tests outside it can be arbitrarily
expensive. Expected length O(n) alone does not bound this union.

### One end, or neither end

Give a test to each label. In hindsight mark one prefix of each
realised path. Suppose the union of their probes has size V, and
every true fundamental exchange outside a set S of s exceptional
labels is queried by **one** endpoint's prefix. In any matching of
j edges at least j−s have distinct paying endpoints. Under the
uniform law, (1) in probability form gives, for every surviving rival,

    |G(p) − G(q)| ≤ s + nV/(d+1).

This is useful at constant error with d linear. It gives a different
tradeoff from the [two-ended clock](DISAGREEMENT_CLOCK.md), which
can solve exactly at cost V when s=0. More generally, assign each surviving edge
to any test whose marked prefix asks it. If each test is assigned
at most a edges of a given matching, the second term becomes
a·nV/(d+1). The assignments only need to exist for each
matching separately. A transitive proof of a matched orientation
along a prefix also suffices, since some reply in it must differ.

For a concrete example, on the promised
[hidden translations](../adaptive-tests/SHIFT_PAIRS.md#a-hidden-translation)
each left target can read the same selector comparisons to discover
the shift and then query its own pair. Neither right targets nor
selector labels have to do any searching. All 2r searches together
need at most 2k' + 2r distinct queries for r = 3^k', testing two
of the three selector slopes per coordinate against a fixed target.
A pair of promised orders differing in shift separates on the common
prefix. At equal shift every changed winner gives a distinct successful
test. This illustrates the accounting on a known easy adaptive example.
It does not improve its direct two-batch solution.

## How to analyse a distribution without writing down a test

For a fixed assignment, give pair i initial mass equal to its
probability divided by |Bᵢ|. Keep unnormalised masses throughout.
At a node with live pairs A, a query e partitions them into

* hits H with e allowed and replies different,
* losses L with e outside the allowed set,
* continuations C₀, C₁ with e allowed and common reply 0 or 1.

A loss counts even when the forbidden query separates the orders.
The maximum score from A is the maximum over unused queries of

    mass(H) + value(C₀) + value(C₁),

with value zero on exhaustion. Remove e in both subcalls. Each
subcall gets its own test. This follows by conditioning on the first
query, since lost pairs can never contribute. The partition is a
calculation on a distribution. The running test sees only replies.

For instance it suffices to have a potential Φ(A,unused) bounded
below by c/n at the root for every distribution, zero at exhaustion,
such that some query satisfies

    Φ(parent) ≤ mass(H) + Φ(left) + Φ(right).

Induction and the game give depth at most n/c. A query with no
immediate hits can be the best move, as happens when discovering
a hidden translation before testing its private pairs. The simpler
potential α·mass(A) works whenever a query can ensure
(1−α) mass(H) ≥ α mass(L) at every nonempty reachable state and
no live pair remains at exhaustion. In particular a test may lose
constant mass while still giving linear depth when |Bᵢ| = O(n).

## Remaining question

Can the matroid structure supply allowed sets of size O(n) such that
**against every distribution of far pairs**, one adaptive test reaches
a disagreement within the assigned sets with constant probability?
The game proves this is sufficient, and necessary for linear
deterministic separation, by padding the optimal path with arbitrary
queries up to the available budget if desired. Arbitrary short
certificates need not be discoverable inside their assigned sets.
The test receives neither the realised pair nor those sets.

## Verification

[ProbeTickets.lean](../../LinearMatroid/ProbeTickets.lean) implements
the scheduler, proves the cost and Hall bounds, and applies the
possible-swap matching theorem to any rank oracle satisfying the
matroid axioms. [PrefixGame.lean](../../LinearMatroid/PrefixGame.lean)
compiles to explicit binary query trees, proves equality of the paid
transcript with the compiled path in reverse storage order, and proves
the integer equivalence in both directions. The finite minimax and
price versions, fundamental exchange application and repair composition
are written arguments.

For randomised matroid optimisation the [posterior game](POSTERIOR_GAME.md) restricts the adversary to conditionally independent draws and allows preliminary reports.
