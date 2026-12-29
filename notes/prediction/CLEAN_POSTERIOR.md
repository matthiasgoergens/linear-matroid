# A hard conditional distribution in every surviving gap

[Repeated cleanup](../pivots/GAP_REPLAY.md) keeps the same constants across arbitrarily many calls, charging the total cost to outside comparisons.

The [hidden interval argument](../general/CELL_CLOSING.md) bounds
worst-order costs in slices with hindsight boundaries. For pivots
we can get something different. After a little more work **every
remaining gap is hard under its actual conditional distribution**.
This holds at every reached transcript, even for a tiny component
of one gap, with no additive error in the local bound.

Use the [local record](LOCAL_RECORD.md) with reciprocal price R.
After any preparation costing P comparisons in expectation let Z be
an observable set of omissions, z = E |Z|. The preparation may
inspect the weights by comparisons. The procedures below may use
the prior. All guesses concern a minimum basis with public tie
breaking. Structural computation is free.

## Version 1. Produce residual minors

Delete Z. Whenever we know an ordered partition of the remaining
labels, we can split into slices by contracting earlier parts and
restricting to the current part. We may also split direct sums.
These operations preserve the whole greedy mask. Allow further
comparisons of **any original labels**, including labels already
removed. An action may guess a nonempty batch of current memberships,
then contract the guessed winners and delete the guessed losers.
Errors are measured against the optimum just before the action.
The algorithm never receives the error count.

There is a cleanup using expected O(P + Rz) additional comparisons
and fixing O(P/R + z) labels in expectation. At each positive-mass
terminal transcript the following holds. Take any continuation
of these operations, letting q count new guesses, e local errors
and c comparisons. Let W be the sum of conditional membership
variances of the residual problem, with W' its final counterpart
on the then remaining labels. Conditional on that terminal transcript,

    E q + (W − E W')/1000 ≤ 12 E c / R + 48 E e.               (1)

This holds also on any single residual component or collection of
components. Queries may still use other components. In particular

* a solver for m surviving answer bits without error needs at
  least Rm/12 expected comparisons, with no correctness requirement elsewhere,
* each membership probability lies in [1/49, 48/49],
* the sum of expected squared changes of all membership probabilities
  from an experiment of cost c without fixings is at most 12000 E c / R,
* repeated adaptive guesses are priced against their **current**
  local optima. The bound charges the errors once across all rounds.

In the first item report only the m correct bits and stop. The
expected variance of untouched bits before forcing cannot increase,
but forcing can change the residual problem. Correct fixings preserve
the other memberships, so in this case the variance term is
nonnegative. The single-label calculation is below.

### Proof

At the end of preparation choose a policy maximising the expected
left side of (1) less its right side, starting on the deletion of Z.
The empty policy has value zero. Repeated comparisons can be answered
from history, each batch removes a label or more, and nontrivial
splits only refine the current partition.
Use just the known initial ordered slices, with direct sums and
subsequent certified refinements if desired. There are finitely
many relevant deterministic policies. Their rewards are computable
from the prior. At a reached leaf a profitable continuation would
strictly increase the original objective, since the variance
difference telescopes and local errors are charged at their original
times. This proves (1). For a continuation on a subcollection,
untouched components can only lose variance in expectation by total
variance. Randomised continuations follow by conditioning on coins.

Here is the cost argument. In this paragraph q,e,c denote expected
totals during cleanup, and J is the expected drop of variance during
cleanup. Lift the exact pending answers and the frozen guesses to a
mask on the original live labels. Initially its discrepancy from
the original optimum is at most |Z| by deletion. Each batch changes
the mask by at most twice its local errors, including the spill
onto the remaining labels by [batch forcing](BATCH_SPILL.md).
Thus its final expected discrepancy is at most z + 2e. Applying the
record to the frozen guesses gives

    0.1735 q ≤ (P+c)/R + 2.001 (z + 2e).

The initial expected variance after deletion is at most the original
variance plus z. The final expected variance, adding back frozen
guesses of zero variance, is at least the posterior variance of
the original live bits less z + 2e. Here the live set depends on
preparation. To compare the *same* coordinates at both ends, use
the expected variance of the original live bits immediately after
preparation as the common reference. Their expected drop is bounded
by the drop over all coordinates from before preparation, by total
variance conditional on preparation. The record bounds that drop.
Both discrepancy estimates use the 1-Lipschitz function p(1−p).
We obtain

    J ≤ 1000 (P+c)/R + 2z + 2e,
    12 c/R + 48 e ≤ q + J/1000.

Together these give q + c/R + e ≤ 32 (P/R + z).

For a single guess of error probability u, the expected variance
increase outside its coordinate is at most u. Its own decrease is
u(1−u). Thus 1 ≤ 48u + u²/1000. In particular u ≥ 1/49.

## Application to pivots

Choose and order k pivots for O(n) expected comparisons with
log₂(2 + log₂(k+1)) ≤ c₀ R for the absolute constant of
[pivot escape](../pivots/PIVOT_ESCAPE.md). In another O(n) expected
comparisons we know the exact buckets of all labels outside an
observable Z of expected size O(n/R). Include each pivot as its
own bucket. Apply Version 1 to this preparation. The total work
in comparisons is still O(n) in expectation, and n − O(n/R)
labels survive in expectation. Every nonempty surviving gap
satisfies (1) under its induced conditional law. No singleton
can survive, since its optimum is known for free.

These are genuine minors. They may differ from the original gap
slices because we deleted Z and forced the cleanup batches.
The earlier pivot argument uses only a comparison movement bound
and a bound for guesses. Both follow here. For guesses in one batch
with e errors, variance on the remaining bits can increase by at
most e in expectation. Thus even on one surviving gap we can run
the pivot argument again with changed absolute constants. This
does not yet pay for an unbounded number of refinements.

## Version 2. Keep the original rank function

There is a separate cleanup at the same asymptotic cost. Instead
of forcing, mark O(P/R + z) live labels in expectation. At every
reached terminal transcript take any continuation reporting distinct
unmarked live labels. For each report it may choose as target the
original bit, the bit after contracting Z, or the bit after deleting
Z. It can even use a greedy test with any subset of Z adjoined to
the cheaper live labels, chosen separately for each test. Then

    E q ≤ 12 E c / R + 24 E e.                                 (2)

Indeed optimise this payoff after preparation, marking exactly the
labels reported. Extending the tree on unmarked labels proves (2).
The two extreme masks bracket every allowed test by diminishing
returns. Their Hamming distance is r(E−Z)+r(Z)−r(E) ≤ |Z|.
Thus against the original answer the optimal tree has at most
e + z expected errors. The record and nonnegative objective imply

    12 c/R ≤ q ≤ 12 P/R + 25 z

for its expected cleanup totals. The two versions choose different
policies and make different promises.

### Simultaneous local expansion

At any such leaf let X be any m unmarked live labels. Contract
any public C disjoint from X whose live members precede every
member of X, allowing arbitrary omitted labels in C. Restrict to X.
If a solver for this restriction under the conditional law costs
s expected comparisons, then

    m − r_{M/C}(X) ≤ 12 s / R.                               (3)

Report every rejection against the contract-all-Z target. Its
predecessors include every contracted label and every cheaper
member of X, so these reports are correct. Apply (2). In particular
a circuit in this restriction has length at least 1 + R/12 by
reporting its maximum. The reversed dual gives the other direction.

For X inside a union of consecutive pivot buckets take C to be
the earlier live labels plus any choice of omitted labels outside
X. The inequality holds for **all choices simultaneously**, using
s ≤ m R(m) for the worst rate through size m if needed. Apply the
dual with later buckets to bound dual nullity in the same interval
slice. Thus on the unmarked labels of every original grid interval
the connectivity of X in that slice is at least

    m (1 − 24 R(m)/R).

For this structural conclusion even the actual omitted predecessors
work, since every fixed choice has the uniform worst-order bound.
The conditional cost statement itself uses a public choice. We
cannot give a solver hidden positions of omitted labels for free.

[Lean](../../LinearMatroid/CleanPosterior.lean) checks the leaf
improvement inequality, the two budget calculations, one-step
discrepancy accounting, bracketing and the restriction test. The
policy construction and probability arguments are written proofs.
