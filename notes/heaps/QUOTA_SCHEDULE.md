# Choosing a nested relaxation by scheduling jobs

[Scheduling on a forest](QUOTA_FOREST.md) extends both the total
and clipped identities to arbitrary laminar relaxations.

Start with an arbitrary matroid M on E. Give me a list of sets
F₁,…,Fₘ whose ranks I would like a nested relaxation to reproduce.
The sets need not be flats, nested, or even distinct. Here is an
exact scheduling interpretation. All the preparation can be done
without weight comparisons, potentially by exponential search.

* At time i release a fresh job for each label of Fᵢ.
* Each job may run once in any slot from its release through m.
* A slot may run any independent set of labels of M. Two copies
  of the same label cannot run in the same slot.

If nothing waits, we can run B = ∑ r(Fᵢ) jobs. Call the maximum
number **above B** the surplus.

**Theorem.** The least total rank error of any nested relaxation
on the listed sets is exactly the **minimum surplus over orders
of the release rows**. There is also a fixed-order theorem below.
One maximum schedule constructs the relaxation for that order.

For example, take two disjoint parallel pairs and release one
pair per slot. We can run three jobs by delaying a copy from the
first pair. We cannot run four. Whichever order we choose, one
unit of rank error is unavoidable for a nested relaxation. The
example is easy for branching quotas.

## The fixed-order identity

Write

    loss(F,A) = r(A) + |F outside A| − r(F).

This is nonnegative by unit rank increments. For the prescribed
order the surplus equals

    min over A₁ ⊆ … ⊆ Aₘ of ∑ loss(Fᵢ,Aᵢ).                  (1)

For an upper bound, charge jobs released outside their Aᵢ once
at release. Every other job run in slot j is in Aⱼ by nesting.
At most r(Aⱼ) such jobs run there. Sum and subtract B.

For equality we give the exchange proof of the matroid union
formula specialised to the slots. Fix a maximum schedule. From
it allow any sequence of moves replacing one job in a slot by
an unscheduled eligible job, preserving independence. Call a job
reachable if it is unscheduled in some schedule reached this way.
Let U be all reachable jobs and put

    Aᵢ = labels of jobs in U released by time i.

These sets are nested. Consider a slot i in any reached schedule.
An unscheduled eligible job x is spanned by the slot, or the
schedule could be enlarged. Its fundamental circuit uses only
reachable jobs, since replacing any other circuit member by x
makes that member unscheduled. This includes parallel copies and
the singleton loop case. Thus x is spanned by the reachable part
of the slot.

Every allowed move replaces a reachable job by one already spanned
by that part. Independence and equal cardinality preserve its span.
Following the moves back to the original schedule shows that every
label of Aᵢ is spanned by the original reachable part in slot i.
That part therefore runs exactly r(Aᵢ) jobs. All jobs outside U
run, including all jobs released outside their Aᵢ. This attains
the upper bound, proving (1).

## From a chain to a matroid and back

Give the sets Aᵢ their actual ranks as upper quotas. Include ∅
and E with their ranks. The resulting nested matroid N contains
every independent set of M, has the same rank, and satisfies

    r_N(F) − r(F) = min over chain members A of loss(F,A).

This follows by inserting successive differences of chain members
and capping at each quota, as in [nested heaps](HEAPS.md). Even
if a nested relaxation was originally specified with looser quotas,
tightening them to the true ranks cannot increase the error.

Thus any schedule construction gives total error at most its
surplus. Conversely take a best chain, assign each row one
minimising chain member and sort the rows by these assignments.
The assigned members are feasible in (1), so the minimum surplus
is at most the best total error. This proves the theorem. A fixed
order can cost more because the individual minimisers along a
chain need not occur in the prescribed order.

Repeating rows gives integer weights, and scaling gives rational
weights. A second exact objective is the number of rows with
positive error. It equals the **fewest row deletions leaving some
order with zero surplus**. Indeed retain the rows where a chain
is exact, or use the chain from a zero-surplus schedule on the
retained rows. Equivalently minimise the deletion count plus the
remaining surplus. This last formulation works because all errors
are integers. These are total and clipped errors. Neither identity
claims that the average error bounds the largest individual one.

## Consequence for arbitrary weight distributions

Fix a prior on strict orders, breaking ties publicly. For each
order, list the prefixes **ending at a true greedy rejection**,
including the rejected label. Pool these lists with the probabilities
of the orders as weights. This is an unweighted computation on the
specified prior, with no observations of the actual order. Let D
be the minimum deletion mass in the preceding paragraph. For real
probabilities minimise over the same finite set of chains.

Choose the resulting chain and find its minimum basis H in
[linear comparisons](DIRECT.md). Write G for the true answer.
On every order,

    |H minus G| ≤ number of listed prefixes with positive error.

Indeed at any false positive, the relaxed count rises while the
true count stays fixed. Just before it, the relaxed count was
already at least the true one. The prefix ending there therefore
has strict rank error. Each false positive has its own prefix.

In particular E|H minus G| ≤ D. If D ≤ n/96 uniformly for each
matroid and prior, finite minimax gives a randomised predictor
with that guarantee on every input, and [prediction repair](../repair/PREDICT.md)
gives exact expected linear comparisons. The same argument allows
an initial O(n) comparison experiment and a new schedule on each
posterior, with D averaged over transcripts. Without preparation this fails
even for forests on the [two-triangle prior](../trees/CROSSING_PREFIX.md#consequences-and-a-limitation).
The version with preparation remains open.

More quantitatively, take the [low learning rate priors](../prediction/RECORD_RATE.md)
that must exist if the conjecture fails. Put pₓ = Pr[x in G] and
V = ∑ pₓ(1−pₓ) > n/192. For **any** expected linear preparation,

    E D ≥ V/2 − o(n),

where D is evaluated on the posterior. To see this include the
nested solve in the transcript, with final marginals q. The low
rate gives E∑(qₓ−pₓ)² = o(n). Conditional expected Hamming error
of H is at least ∑ min(qₓ,1−qₓ) ≥ ∑ qₓ(1−qₓ). The latter has
expectation V−o(n). Divide by two since both sets have equal size.
In fact the first inequality and Cauchy–Schwarz allow the stronger
lower bound ∑ min(pₓ,1−pₓ)/2 − o(n). Thus on such priors it must
remain expensive to suppress all scheduling surplus even if we
may reorder the rows arbitrarily after seeing the transcript.

## A structural use independent of the prior

List the cyclic flats. If the best schedule has surplus b then
its relaxation has at most floor(b/(d+1)) flats with rank gap
greater than d. The [gap-height algorithm](../structure/GAP_HEIGHT.md) may
use that bound, or inspect the actual chain height. One can
also discard any family of flats of bounded inclusion height
before scheduling, adding its height to the bound. The prior
version instead charges the actual prefix sets, which can be
much less restrictive than asking for exactness on their cyclic
cores.

## Verification

[Lean](../../LinearMatroid/QuotaSchedule.lean) proves the span argument
for deleting nonreplaceable jobs, invariance in the direction
needed along exchange paths, saturation from those paths, nesting,
the terminal counting step and the false-positive implication.
Mapping schedules to the abstract exchange paths, the optimisation
over row orders and the distributional argument are written proofs.
[The checker](../../scripts/check_quota_schedule.py) enumerates schedules, explores
their swaps, and compares with independent dynamic programming on
chains. It also tests the free-order identity by enumerating maximal
chains and row permutations. Run `python3 -B scripts/check_quota_schedule.py`.
