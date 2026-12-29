# Predicting positions among many pivots by rank alone

[Slack codes](SLACK_CODE.md) remove the independent rounding charge on local record priors, with a small overhead per binary level.

**[Encoding the whole recursion](FORECAST_CODE.md)** improves the
conditional O(n log log n) bound below to deterministic O(n)
comparisons under the same hypothesis.

Choose **any** k pivot labels in an n-element matroid. Here is a
deterministic comparison algorithm to sort them and locate every
other label among them. The pivots need not be ordered in advance.
It takes advantage of the small independent rounding deficit case
left open by [pairing before seeing weights](../rivals/SLACK_GRAPH.md).

Let R be a fair independent subset. For a set A put

    c(A) = E[|R| − r(R)] + r(A) − |A|/2.

This is always nonnegative. Indeed r(R) ≤ r(A) + |R−A|.
Let P_y denote the labels strictly cheaper than y, using public IDs
to break ties. Put C = ∑_{pivot y} c(P_y). The comparison count is

    O(n + C),     or O(n log(2 + C/n)) using exponential search.

There is no extra k log k term. The algorithm needs neither C nor
the sets P_y. Unweighted computation, including exponential sums of
ranks, is free. [The sorting lower bound for unrestricted
orders](../heaps/LOCAL_PIVOTS.md) still applies when C is large.

On [two complementary bases](FLAT_PREFIX.md), c(A) is the sum of
the independent rounding deficit D and half the prefix excess
2r(A)−|A|. Thus if D and all pivot excesses are O(√n), we can
sort √n arbitrary pivots and report **all** the gaps in O(n)
comparisons. Even average excess O(√n) suffices for random pivots.

## A game with a hidden set

Imagine having to guess membership of each successive label x in
a fixed set A. Receive the true bit after each prediction. The reveal
order can be arbitrary. Write P for the previously revealed members.
Over a fresh fair subset S of the labels still to come, compute

    q = Pr[x raises rank over P ∪ S].

Guess yes if q ≤ 1/2. In particular we guess membership when x is
usually **dependent**. For example, after seeing a member of a
parallel pair we predict membership for its mate with certainty.

**Identity.** Charge q/2 on a true yes and (1−q)/2 on a true no.
The sum is exactly c(A), for every reveal order. A mistake costs at
least 1/4, so at most 4c(A) mistakes are possible.

To see the identity, imagine a set with all past bits fixed to
their answers and every unrevealed bit fair and independent. The
expected rank changes by q/2 on a yes and −q/2 on a no. Adding
1/2 on each no gives the charges above. The end rank is r(A),
the initial expectation is E r(R), and there are n−|A| no bits.
This argument works even for adaptive reveal orders by evaluating
the same potential separately at each state.

The number of sets with c(A) ≤ b is therefore at most
∑_{j≤4b} binom(n,j). Just encode the mistakes in a fixed reveal
order. Even adaptive shattering trees without repeated labels along
a path have depth at most 4b, by always taking the wrong branch.
In particular when D = o(n) on two bases, all prefixes of excess
o(n) come from a family of subexponential size for any fixed
sublinear bound. Charging separately for encoding every prefix
would miss the following stronger comparison result.

## One slot for all thresholds

Process pivots first in arbitrary order, then the remaining labels.
At x run the prediction rule for each previously processed pivot y,
with hidden set P_y. Previous bits are available from the maintained
order and slots. The sets of past members are nested in pivot order.
Using the same future S in the rank tests, diminishing returns makes
q nonincreasing. Thus all predictions say that x occupies a single
slot. Find its true slot by walking from there until bracketed.
Insert x into the pivot list if itself a pivot. Once all pivots
are known, record only the slot of each subsequent label.

The distance walked equals the number of wrong predictions about x
for the pivots already present. Fix any pivot y in hindsight. Its
charged mistakes are a subset of the mistakes of the hidden-set game
for P_y on the **entire** reveal order. At the time y is inserted
its own bit is false and all earlier bits are known. There is no
need to have actually made the earlier predictions. Thus the total
distance is at most 4C. Bracketing adds at most two comparisons per
label. Exponential search from the prediction followed by binary
search costs O(1 + log(1+distance)) per label. Apply concavity.

## Exact balanced slices for optimisation

Let b be the average c(P_y) over all labels. For **every** fixed
weight order and 1 ≤ k ≤ n, we can partition into k consecutive
groups of sizes differing by at most one with

    O(n log(2 + kb/n))

expected comparisons. Choose k uniform distinct pivots, apply the
algorithm and use E C = kb. Inside each returned gap of length g
there are at most 1 + 2kg/n target boundaries, as each target
group has size at least n/(2k). Handle boundaries at pivots directly.
Successive linear selections inside the gap cost O(g + kg²/n).
The expected sum of squared gap lengths is O(n²/k). Indeed two
positions distance d apart can share an open gap only if the sample
avoids all d+1 intervening positions including endpoints, of probability
at most exp(−kd/n). Sum over the first position and both directions,
including the diagonal separately.

Solve the resulting k ordinary minors independently, restricting to
each group after contracting all earlier groups. Greedy spans the
earlier groups, so the union is exactly the global optimum. In
particular k of order n/(1+b) leaves instances of size O(1+b)
after linear expected comparisons. The same k need not work on
every order. A public upper bound on b suffices to choose it.

One consequence is a conditional O(n log log(n+4)) exact algorithm.
If every interval minor reached on an input has b ≤ K m^α at its
own size m for fixed K and 0 < α < 1, take k = ceil(m^(1−α))
there. Interval sizes drop to at most ceil(m^α), so only
O(1 + log log(n+4)) levels are needed with fixed small base cases.
Use original inherited order. No two-basis hypothesis is needed for
this statement. It requires the bound on descendants as well.

## Unequal probabilities

For independent rates p_x, use those rates in S and guess yes when
q ≤ p_x. Charge (1−p_x)q on a yes and p_x(1−q) on a no. The same
calculation gives total

    E[|R|−r(R)] + r(A) − p(A).

Every mistake costs at least p_x(1−p_x), and predictions are still
nested. Thus the slot bound applies with distances weighted by these
variances. Bounded-away-from-extreme rates give the same comparison
theorem up to constants. This version can use nonuniform posterior
winner marginals. The probabilities need not be feasible basis
marginals for the calculation itself.

## Limits and checks

Even the balanced uniform matroid has D of order √n. Near-tight
prefixes alone do not bound D, as disjoint pairs have D = n/8
even with the two members of every pair consecutive. The theorem
does not yet give a linear sum of the costs across recursive levels.

[Lean](../../LinearMatroid/PrefixForecast.lean) checks the fair-coin
identity and mistake bound from the rank axioms, nesting and the
slot-distance identity. The search, sampling and recursion bounds
and unequal-rate extension are written proofs.
[The executable check](../../scripts/check_prefix_forecast.py) exercises pivot
insertion, slot location, exact bills and lifting on binary and
Vámos examples.
