# Deterministic optimisation beyond independent pairs

[Paths with a common cut](PATH_FILTER.md) give deterministic O_k(n log₂(2t))
comparisons when a direct sum of t circuits of size k+1 is excluded
as a minor, for every fixed k. The dual exclusion alone also suffices.

[Four-element circuits](FOUR_FILTER.md) give a one-sided exclusion theorem.
Excluding a direct sum of t such circuits suffices for deterministic
O(n log₂(2t)) comparisons. The dual exclusion alone also suffices.

[Parking early keys](../batches/PARKED_EXTREMA.md) gives deterministic linear filtering
for a supplied basis under the circuit exclusion alone at fixed k,t.
The choice of sample is a separate step.

Let P be the rank-one matroid on k+1 parallel elements, Q its dual
(the single circuit on k+1 elements), k ≥ 1. Suppose the matroid
excludes **both** of these minors:

* the direct sum of t copies of P,
* the direct sum of t copies of Q.

**Theorem (written proof).** Exact minimum basis takes deterministic
worst-case O_k(n log₂(2t)) comparisons. In particular the bound is
linear for fixed k,t. We use strict order and free structural work.
One may use different fixed sizes and multiplicities by taking their
maxima, since deletion shortens P and contraction shortens Q.

This extends [the parallel pair result](UNIFORM_FILTER.md), which is
k=1. For k ≥ 2 the class even contains arbitrary direct sums of
parallel pairs. The [randomised circuit theorem](../prices/CIRCUIT_PRICES.md)
requires only one exclusion. The gap between these results is
explained below.

## 1. A one-sided low-rank step

Write D = 65536 k. Suppose 0 < r ≤ n/D and only the parallel-class
exclusion holds. We can reduce the problem to two successive ordinary
restrictions of total size at most n/3, at the stated overhead.

For any basis F assign every nonloop outsider x to its heaviest
exchange partner w(x) in F. As in [the deterministic sample](UNIFORM_FILTER.md#1-what-the-filter-must-avoid),
the counts per partner determine the assignment. Call a partner
heavy if assigned at least k outsiders. Ignore all light groups,
at a loss of at most (k−1)r outsiders.

The heavy partners have an order code of at most r ceil(log₂ t)
bits. Impose that the other members of each fundamental support
precede its chosen maximum. For an antichain among heavy maxima,
choose k assigned outsiders per member. Each support meets the
antichain in precisely its own maximum. Contract F outside the
antichain, then restrict to the antichain and these outsiders.
Every chosen outsider becomes a nonloop parallel to its maximum,
and the maxima are independent. An antichain of size t is impossible.

Run [the two price probes and hitting construction](UNIFORM_FILTER.md#2-make-simultaneous-one-sided-approximations)
for heavy groups only. The counts already identify those groups.
Forecast blanks on the others. The same bound of binom(n,r)³
candidate prefix masks applies. We obtain one spanning sample A
of size at most n/8+r. For its optimum F, the set Z of nonloop
outsiders beating w(x) misses A and satisfies

    |Z| ≤ n/8 + n/32 + (k−1)r.

The sample hits every large core, the two searches miss at most
n/32 heavy-group labels, and the last term covers every light group.
These conclusions hold on every completion of the transcript.

After solving A we need to **identify** Z. For each outsider ask
for the maximum of its support, using F as keys. This incidence
graph excludes t induced k-stars centred on keys, by the same
contraction argument without the ordering constraint. Apply
[thresholded set extrema](../batches/HEAVY_EXTREMA.md), then compare
each outsider to the returned maximum. This costs O(n + kr + r log₂(2t)).
The keys accepted in that algorithm need not be the heavy partners
used to choose the sample. The second solve is on F ∪ Z. Total size
is at most 9n/32 + (k+1)r ≤ n/3. Rank zero is free.

## 2. Get many distinct nominations at low suspension cost

In a general call dualise and reverse if necessary to have rank
r ≥ n/2. Our hypotheses are symmetric. Put A = D+1 and
η = 1/(16 A^(k+1)). Apply the [circuit price preparation](../prices/CIRCUIT_PRICES.md#2-a-short-price-menu-with-exceptions)
to the **dual** in reversed order. Its excluded circuit sum follows
from our parallel-class exclusion in the working orientation.
The price probes are deterministic. Complement the proposed dual
basis to get a basis B. In original order we have a public
exceptional set of at most ηn labels. At each nonexceptional
b in B all but k nonexceptional exchangeable outsiders are
certified dearer than b. This follows by reversing the certified
dual comparisons. The actual basis witnesses existence, and
enumeration finds a qualifying proposal and exceptional set.

Ignore exceptional rows of B. Initially suspend all exceptional
outsiders by deletion. In each round every remaining row nominates
the cheapest of itself and its unsuspended exchangeable outsiders.
Only k candidates besides itself need comparisons. Suspend all
newly nominated outsiders before the next round. Use rounds 0
through k and record the numbers hᵢ suspended before the round
and wᵢ distinct nominees. Then

    h₀ ≤ ηn,    hᵢ₊₁ ≤ hᵢ + wᵢ,    wₖ ≥ n/2 − ηn.

Indeed a row not yet nominating itself consumes a fresh candidate.
Put z = max(0, maxᵢ(wᵢ − D hᵢ)). Iteration gives

    wₖ ≤ A^k (D h₀ + z),    z ≥ n/(4 A^k).

For the second inequality use A^k D η ≤ 1/16 and η ≤ 1/16.
Take a maximising round, giving w ≥ n/(4 A^k) and D h ≤ w.

## 3. Restore all suspended labels exactly

Keep one row per distinct nominee and provisionally contract all
other members of B. By the [nomination lemma](../certificates/NOMINATION.md#2-keep-one-row-per-distinct-nominee)
the nominees W form the whole projected optimum in the absence
of the h suspended labels. For each representative the hyperplane
spanned by B minus that row contains the contraction and every
cheaper unsuspended element, and excludes its nominee. Thus each
nominee wins. Restoring the suspended set H only removes old winners
among the previously present labels. Solve on W ∪ H in that
projection, using its reversed dual of rank h. This is a low-rank
call of size w+h since D h ≤ w. Here we use the **other exclusion**.
The w resulting primal winners are genuine global winners by
diminishing returns. Undo all provisional decisions, contract only
these winners in the original problem and recurse on n−w labels.

Price general calls at their size and low-rank calls at half their
size. Low-rank children of a general call and the remaining general
child together weigh

    (w+h)/2 + n−w ≤ n−w/4 ≤ (1 − 1/(16 A^k)) n.

A low-rank parent passes at most two thirds of its weight to general
calls by Section 1. Zero-size calls stop. Summing the geometric series
proves the deterministic theorem.

## The remaining asymmetry

In the rank-one exclusion alone we can do the low-rank step directly.
But restoring suspensions can require low rank in the reversed dual,
which has the circuit exclusion instead. That bounds stars centred
at **queries** in the filter, whereas thresholded extrema requires
control of stars centred at **keys**. Merely interchanging the two
sides would change which maxima we return.

## Formal scope

[HeavyExtrema.lean](../../LinearMatroid/HeavyExtrema.lean) checks the
threshold scan invariants, low-rank size estimate, growth recurrence
and restoration charge. [UniformFilter.lean](../../LinearMatroid/UniformFilter.lean)
includes the hitting-set lemma and [Nomination.lean](../../LinearMatroid/Nomination.lean)
the projected winner and restoration arguments. The graph and menu
bounds, choice of parameters and complete composition are written
proofs. The exhaustive tests concern the extrema primitive only.
