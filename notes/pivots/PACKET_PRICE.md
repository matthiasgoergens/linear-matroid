# Paying once for each hidden interval

Suppose a programmer knows several algorithms for local problems.
After seeing the whole price order we could cut it into consecutive
packets and choose a different algorithm inside each one. Can we
get the same total bill without knowing where to cut?

**Yes, up to the cost of describing the partition and a linear
overhead**, when the price of an individual problem cannot rise on
taking an interval minor. The sum of prices can rise arbitrarily
on subdivision. That is the obstacle to just running the old
[bracket algorithm](BRACKET.md) with one fixed stopping test.

For example, allow a menu of exp(O(n)) ordered partitions with any
sizes. For each packet B contract all earlier packets and restrict to
B. Let d(B) be the largest nullity of any rank-sized set in this minor.
If *one* consecutive proposal on the actual order has

    Σ d(B) = O(n / (L log₂(2L))),     L = (1+log* n) log₂(2+log* n),

we can find the exact minimum basis in expected O(n) comparisons.
There is no bound on the worst packet's error fraction. We need
neither the right proposal nor the local error budgets. On the
[binary pivot examples](../structure/PIVOT_LOAD.md#what-does-work-here)
with the small-nullity choice of diagonal blocks, we can thus hide
the packet layout in such a menu. The solver will choose where to
make local selections.

## Price theorem

For an interval I with preceding set P, give a nonnegative price
c(P,I) computable from these two sets. Require only

    c(P ∪ X, I) ≤ c(P, X ∪ I ∪ Y)

for disjoint pieces in that order. Let A be any hidden partition
into consecutive nonempty packets under a joint prior on strict
orders and partitions. Its cost c(A) is the sum of the packet prices.
For 0 < ε ≤ 1/2 an algorithm seeing the prior produces a certified
ordered partition D with

    E comparisons = O(n + H(A)/ε),
    E c(D) ≤ E c(A) / (1−ε).                                 (1)

It may produce a partition outside the support. There is no
independence requirement, even inside packets. All logs are binary.
Only comparisons are charged. Prior calculations can be enormous.

For any public subprobability w on proposals there is also one
randomised algorithm satisfying, on each order and for every
consecutive proposal A of positive mass,

    E [comparisons + c(D)] ≤ c(A)/(1−ε)
                              + O(n + log₂(1/w(A))/ε).         (2)

The same holds with a common nonnegative multiplier on both prices.
The separate guarantees in (1) are prior guarantees. To obtain (2),
against any input distribution select a benchmark minimising the
right side on each order. Its entropy is at most its expected
description length. Apply (1), subtract the benchmark bill, and
use finite minimax as in BRACKET. Unsupported inputs can always
be sorted. For n = 0 nothing is needed.

## Keep the pieces credible until the end

Maintain a partition into known consecutive pieces called atoms.
We want **each final atom**, conditional on the full comparison
history, to have probability at least 1−ε of lying in a single
A-packet. We do not require all atoms to succeed together.

Use the insertion, stale-bracket checks and greedy cuts in
[BRACKET](BRACKET.md#inserting-into-a-chain-without-finishing-every-search).
Scale the three thresholds .0001, .005 and .1 by ε. Thus every
informative comparison pays Ω(ε) bits about A. The stale-bracket
retry probability remains at most 1/20. Every open piece receiving
a deferred label is supported by a bracket whose endpoints are
in different packets with probability at most ε/10 **before**
the assignments. Keep cut anchors as singletons. A piece containing
only sorted anchors can also be split into singletons.

After assignment retain each remaining piece provisionally. Whenever
its posterior probability of crossing a packet boundary exceeds ε,
reopen it, running the same phase with its interior anchors retained.
Check all outstanding pieces again after further evidence, including
evidence from other pieces. Terminate when every piece passes.
No comparisons from the subsequent price optimisation are needed.

To count retries, fix one deferred label just before assignment.
It can enter at most two possible pieces. For either piece the
event of crossing a packet boundary has probability at most ε/10.
At disjoint histories of first reopening that piece the conditional
probability exceeds ε. Hence the probability of such a reopening
is at most 1/10, including the possibility of immediate reopening.
This argument uses the actual random open interval between fixed
cuts, without conditioning first on the label entering it. Thus
a deferred label retries with probability at most 1/5 from this
source. An anchor is never reinserted. The original attempt count
and trial analysis now give the first bound of (1). Reopenings
strictly subdivide a piece by cut anchors. All posterior checks
refer to the original A.

## Merge by shortest paths

At termination index the atoms from 1 through m. For i < j let
c(i,j) be the price for atoms i+1 through j, including their known
preceding set. Find the cheapest segmentation by the recurrence

    d(0) = 0,     d(j) = min_{i<j} [d(i) + c(i,j)].

This uses no comparisons. Trimming the last atom off a segmentation
shows that d is nondecreasing. Put yⱼ = d(j) − d(j−1). Every interval
of atoms satisfies

    Σ_{i<k≤j} yₖ ≤ c(i,j).

Now draw A from the final posterior for analysis. Trim **each**
packet inward to the whole atoms it contains. What remains is one
interval or empty. Its price is at most the original packet price.
Summing the last inequality over these trimmed intervals and taking
the conditional expectation gives

    E[c(A) | history] ≥ Σₖ yₖ Pr[atom k lies in one packet | history]
                      ≥ (1−ε) d(m).

The y's are nonnegative, so marginal probabilities suffice. This is
fractional interval covering in one dimension. A packet contributes
its price just once even when it contains thousands of atoms. Return
the minimising segmentation. Averaging proves (1).

[PacketPrice.lean](../../LinearMatroid/PacketPrice.lean) proves the
shortest path and rounding step. Clear denominators and repeat each
trimmed interval according to its posterior multiplicity. Theorem
`round` produces a segmentation whose cost times the minimum
coverage is at most the multiset cost. [Bracket.lean](../../LinearMatroid/Bracket.lean)
checks the cutting and retry arithmetic. The posterior, minimax
and matroid applications here are written proofs.

## Local prediction and repair

For a matroid N of rank r, d(N) = max over |S|=r of r−r(S)
is minor monotone. Equivalently maximise min(|S|,r)−r(S) over all
sets, since a smaller set can be extended and a larger set trimmed.
Deletion cannot increase this expression. Under contraction of C
compare S with S ∪ C, using |C| ≥ r(C) and the contraction formula.

[PacketDefect.lean](../../LinearMatroid/PacketDefect.lean) proves that
a uniform deficit bound on all subsets passes to every interval minor
(`trim`) and bounds the number of greedy winners missed by selecting
the rank cheapest labels (`select`). The proofs allow a previously
contracted set and use only the rank interface.

Select the r cheapest in each returned packet in linear comparisons.
Greedy takes exactly their rank from them, hence the concatenated
prediction misses at most Σ d(N) true winners. Use
[one global repair](../repair/REPAIR_FRONTIER.md) with the
[general terminal solver](../general/PACKED_FUTURE.md), taking a
common upper rate O(L) on minors of size at most n. This costs
expected O(n + L log₂(2L) Σ d(N)). Apply (2) with the corresponding
price multiplier. This proves the opening example.

More generally set c(N) to the best worst-order expected number of
comparisons **plus** λ times the expected number of wrong bits for
any local predictor, minimising the worst expected combined bill.
This price is minor monotone. Simulate a parent predictor with the
contracted labels first and deleted labels last in public orders.
On the remaining labels the true bits agree and comparisons with
the added labels are free. One can optimise the finite game by
unweighted search. Thus we may trade local work against mistakes
separately in every hidden packet and repair just once.

## What a counterexample must preserve

Take c(N) to be the optimal worst-input expected comparisons for
exact optimisation. The same simulation proves monotonicity. If
the linear conjecture fails, take a sequence of records R tending
to infinity for c(N)/|N| over sizes up to n, attained by M of size n.
Use a minimax prior on M. After **any** preliminary transcript T
of expected cost o(nR), allow any hidden consecutive partition A
with H(A | T) = o(nR). Then

    E Σ_{B in A} [R |B| − c(N_B)] = o(nR).

Indeed use (1) conditionally after T, choose ε tending to zero slowly
enough that H(A | T)/ε = o(nR), and solve the returned pieces exactly.
The minimax prior forces total cost at least nR. Each summand is
nonnegative by the record definition.

Consequently a random label must usually lie in a packet of nearly
record **worst-case** difficulty, even when the boundaries were
chosen with hindsight. This permits hidden cuts with much more
than linear entropy. Unlike [hard splits](../rivals/HARD_SPLITS.md)
we do not infer conditional distributional hardness within packets.
The new requirement is that any short description of where to use
structurally easier solvers must fail on most of the mass.

[Retired anchors](RETIRED_ANCHOR.md) allow the proposed order to
have hidden exceptions. For the comparison-plus-error price, each
exception costs O(λ) even if it crosses many packets.
