# A signed forecast pays only for its description, even with deadlines

[Fixed stakes](FIXED_PROBE.md) give a deterministic pathwise bound and tolerate incorrect forecasts.

The [deadline game](../lower-bounds/FORECAST_DEADLINES.md) has a
different answer for dense **signed** requests. Give the algorithm
a public menu of at most 2^C plans. At each of at most V visits it
sees a target and a sorted chain. Each plan can ask for one true
inequality between the target and a chain member, or abstain.
The chain, plans' requests and future visits may depend on the
public history. A plan counts only if all its requests on the
realised path are true. A miss means the comparisons have not proved
the inequality by the end of its visit. Ignore later evidence.

**Theorem.** For every integer b ≥ 1 there is a randomised comparison
algorithm using at most 24bV comparisons on every run. On every order,

    E [max misses among truthful plans] ≤ (C+2)/b.

Use zero for an empty maximum. In particular the adversary can choose
the plan **after** the coins. The guarantee is in expectation, and
need not hold for every fixing of the coins. The finite public rules
are fixed before choosing the algorithm, and computation other than
comparisons is free.

With V = nH and C = O(n), we get arbitrarily small constant times n
expected misses with O(nH) comparisons. No sparsity is needed.
For comparison the dense unsigned example in the deadline note
needs Ω(nH log H) even under this expected criterion. Indeed on
uniform digit words the conditional entropy given a transcript is
at most log₂ H times the number of missing digits. Pathwise this
number is at most H−1 times the maximum misses by the boundary plans.
Average first over words with the coins fixed, using the prefix
bound on the mean length, then over coins. The difference persists
with only H−1 unsigned plans.

## Probe the actual slot

Fix any distribution on strict input orders. For now the algorithm
knows it. Use the conditional distribution given **all** comparisons
to date. This is a distribution of the input, unrelated to the
weights we will put on the plans.

Number the gaps of the sorted chain by the number of members below
the target. Call the true gap A. For a lower bound request D ≤ A,
compare A with a posterior median gap p. The trichotomy costs at
most two weight comparisons with the bordering chain members.

* If A = p, the gap is known. Finish this search.
* If A < p, repeat with the new posterior.
* If A > p, count one success. Finish on the b-th success,
  otherwise repeat with the new posterior.

Run a second search in reverse for upper bounds. Use only chain
members distinct from the target. A target already on the chain is
free. Process requests fixed before the two searches. If a history
has zero prior probability, use any bounded fallback, for instance
ending the algorithm and counting all outstanding requests as misses.
Such branches do not affect the prior calculation.

Each strict branch has probability at most half. Success or equality
therefore has probability at least half. A search uses at most 2b
ternary tests in expectation. This includes atoms of arbitrary size.

## Why the direction matters

Give every plan one unit. At each test **only** plans currently
requesting D > p on this side bet their whole mass on A > p.
Double those stakes if correct and discard them otherwise. Leave
all other mass alone. The total mass has nonincreasing conditional
expectation since the bet wins with probability at most half.

A truthful plan never loses a bet. If its request is unresolved,
equality never occurred and each of the b successes had p < D.
Otherwise A > p ≥ D would have certified it. Thus the plan won
at least b bits on that visit. If the worst truthful plan missed M
times, terminal mass is at least 2^(bM) when such a plan exists.
Add one permanent blank plan to cover the empty case. Consequently

    E 2^(bM) ≤ 2^C + 1,      E M ≤ (C+1)/b.

This proof also works for causal branching records splitting mass
among messages. With initial total one, a truthful history with
path price L (negative binary log of all its fractions) contributes
at least 2^(bM−L). Hence the expected maximum of bM−L over a
nonempty set of such histories is at most zero. L can depend on
the transcript. No independence across visits is required.

## Budget and minimax

For V > 0 stop after 12bV ternary tests. Before truncation, let t
count tests and s count successes and equalities. The process

    (4/3)^t 2^(−s)

starts at one and has nonincreasing conditional expectation, since
the chance of incrementing s is at least half. Stop at the budget
or completion. Since s ≤ 2bV, hitting the budget has probability
at most 2^(−2bV), using (4/3)^3 ≥ 2. Charging V extra misses there
adds at most 1/b in expectation. Equivalently count only completed
searches in the betting argument until stopping. For V = 0 do nothing.

Every order distribution therefore admits a deterministic capped
tree with expected worst truthful miss count at most (C+2)/b.
Apply finite minimax with **orders** as columns, capped strategies
as rows and that pathwise maximum as payoff. This gives one mixture
for all inputs. Strategies must implement the public rules, including
an agreed abort convention. No posterior oracle is needed at run time.

## Both searches in the matroid traversal

In [future trees](../general/FUTURE_TREES.md#4-a-single-deterministic-pass)
a hidden plan first names the gap of a cut. For a winner the true
target gap is at most that gap. For an outsider it is at least that
gap. The first search should insert the target whenever it locates
its exact gap. If a forecast gap equals the actual one and insertion
failed, every success in the appropriate orientation had p < D in
that orientation. The same betting proof therefore pays for failed
equalities, even if the weak inequality itself is already known.
Use both orientations on the original chain before inserting.
A known exact gap may also be inserted for free. As before, branch
on the division of cuts after insertion.

For the second search a subtlety matters. The last chain member
at or before a winner's cut need not be above the winner if they
share a gap. Silence the record on this label unless the first search
proved **strict** gap separation from its forecast in the right
direction. This is affordable even when the gaps differ. If no
success had p ≥ D, the record won b bets. Otherwise A > p ≥ D
proved strict separation. Equality at a pivot caused insertion.
Thus every silenced true crossing endpoint already earned b bits.
Retain the flag from the original search, before chain growth.

For remaining true records there is now a chain member between the
target and its cut. The final chain still contains it. The winner
can truthfully request an upper bound by the last chain member at
or before its cut, and the outsider a lower bound by the first
member after its cut. These are ordinary signed requests. The
transitive crossing proof in future trees applies without any
change. Discarding records making false bets is safe because the
true history never does.

## What remains

For a traversal with O(nH) visits, a causal price O(n) on the
relevant true histories now suffices for O(nH) comparisons and
O(n/b) expected exceptional labels. More generally one can charge
a price proportional to public errors and absorb it if its coefficient
is sufficiently small compared with b. For a matroid predictor use
the final prediction loss as the minimax payoff, charging n on
abort, with a budget based on an upper bound V ≥ n. This avoids
any need to identify the true history.

The existing general proof charges O(n log H) for tree choices
and O(log H) per changed membership bit. The [packet code](PACKET_CLOCKS.md)
is linear on **one** graph. It has yet to pay for adaptive changes
of graph and public choices. Thus this result removes the extra
logarithm from probing dense signed plans with linear descriptions.
It does not improve the unconditional general comparison bound.

[Lean](../../LinearMatroid/SignedMedian.lean) checks the directional
implication, gain count, fair bet inequality, expected search cost by
tree induction, the clock inequalities, adaptive mass accounting and an integer averaging bound (with one
bit slack). The full probability, minimax and traversal arguments
are written proofs.
