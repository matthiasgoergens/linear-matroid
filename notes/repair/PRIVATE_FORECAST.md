# A different list of forecasts for every label

[Fixed forecasts](CLONE_FORECAST.md) can leave almost every label unresolved even with adaptive global cuts and collateral pivot certificates on a connected nested matroid.

Use a strict cheap-first order on n labels. Give each label x its
own nonempty list of proposed orders of the whole ground set. Charge
separately for any comparisons used to prepare these lists. They can
disagree arbitrarily. We need no advice about which proposals work.

Here is the simplest guarantee. Suppose for each x some proposal
among its first m has bounded [worst retirement error](WINDOW_CUT.md)
at the two true cuts adjacent to x. Then expected O(n log(2+m))
comparisons suffice for an exact basis, even if every proposal gives
a terrible basis globally. For this version use a known constant
error budget and the known list limit m. Below we remove both pieces
of advice and allow a tradeoff with narrowing the price window.

## Why independent searches can share the work

Fix a live cell A as in [window repair](WINDOW_CUT.md). In the cell
minor compute greedy in a proposed order q for x. Call the result B.
If x belongs to B run the [private pivot search](../projections/TARGET_PIVOTS.md)
on x. Otherwise use the dual with complementary basis and reversed
true order. In either case x starts inside the reference basis.

In the primal let P consist of the labels in A cheaper than x.
Each pivot brings in a member of P and removes a label outside P.
Thus there are at most

    rank(P) − |B ∩ P|

pivots, followed by at most one further round to recognise a win.
In the dual take P to be the dearer labels. The dual deficit is
exactly the primal deficit at the cut **after** x by the dual rank
formula. All answers are certified by the extremum tests. Ignore
unfinished searches, and keep every cell unchanged during a phase.

For u live labels, one round with m proposals each asks for at
most um set extrema in each of a constant number of successive
batches. Apply [batched bases](../batches/BATCH_BASES.md) with
rank one and separate the two directions. This costs expected

    O(u log₂(2+m))

comparisons even for adaptive later rounds. This proves the simple
guarantee by taking the entire ground set as one cell. A separate
full prefix repair per proposal per label would lose this bound.

## An adaptive guarantee

For level t of the balanced bisection of the original true order,
let d(x,q,t) be the larger of the two worst retirement errors in
the level-t cell of x, before and after x, using q. Each error is
the maximum prefix deficit over all choices of free labels in the
cell, freezing the rest according to the true optimum. The
[crossing experiment](WINDOW_CUT.md#the-cut-experiment) evaluates
each maximum in one minor. The errors cannot grow with t.

For list index i starting at 1 let h(i) be the least nonnegative h
with i ≤ 2^(2^h). Write qᵢ for x's proposal at that index. Define
b(x) to be the first power of two t ≥ 1 for which some i satisfies

    (1 + d(x,qᵢ,t)) 2^h(i) ≤ t.

Singleton cells ensure finiteness. The factor 2^h(i) is within a
constant of 1 + log₂ i.

**Theorem.** Expected comparisons on each fixed order are at most

    O(Σ_x b(x) log₂(2+b(x))).

For a known general comparison rate J on minors, cap each summand
at J. For just one proposal per label the logarithmic multiplier
can be omitted.

At phase s = 0,1,… put t = 2^s. Bisect the live order to depth
2t as in window repair. On the resulting slices run, for every
h from 0 through s, the first 2^(2^h) proposals per label (or as
many as exist) for 2^(s−h) rounds. Take the union of all settled
target answers and freeze those labels. With u live at entry this
costs expected O(u t (1+s)), including selection. Each h costs
O(u t). With only one proposal keep h = 0 alone.

When a live cell lies inside an original level-t cell, the starting
deficit for any search there is bounded by its corresponding d.
Indeed expanding the slice basis by all true decisions outside the
live cell gives precisely the forecast with those decisions frozen.
This uses the slice identity in window repair separately for each
proposal. Thus x with b(x) ≤ t finishes in the entry h(i) of its
witness, by monotonicity and the product inequality. Conflicts
between completed searches are impossible.

As in window repair at most 2n/2^t labels straddle original
boundaries. The next phase charges O(t log(2+t)) to each of these
and to each x with b(x) > t. The first charges sum to O(n), the
second to the stated bound by geometric growth. Switch to the
general solver before the first phase with t(1+s) > J to get the
cap, since this switch costs at most the skipped phase's budget
and all earlier per-label budgets sum to O(J).

## Forecasts from a distribution

Give each label its own distribution on orders, and use independent
draws within its list. On the fixed true input suppose a draw for x
has probability at least pₓ > 0 of having d at most aₓ at level ℓₓ.
Set

    vₓ = 1 + ℓₓ + (1+aₓ) log₂(2/pₓ).

Then the expected bound is O(Σ_x vₓ log₂(2+vₓ)), again cappable.
Indeed the first successful index I has Pr[I > j] ≤ exp(−pₓ j).
On I ≤ 2^k/pₓ we have b(x) = O((1+k)vₓ) by rounding up the
larger of the level and the product budget. Sum over k ≥ 0 using
the doubly exponential tail. Lists may be generated on demand.
Neither independence between labels nor knowledge of these parameters
is required. Any inequalities for the distributions must hold
conditional on the input and preparation transcript.

This gives a sufficient target for constructing a sampler. It
does not supply a universal sampler. Even a uniform matroid can
have large deficits for uniformly shuffled proposals near its
median cut.

[PrivateForecast.lean](../../LinearMatroid/PrivateForecast.lean)
checks the schedule cost and coverage arithmetic. The underlying
[extremum certificates](../../LinearMatroid/TargetPivot.lean) and
[cut inequalities](../../LinearMatroid/WindowCut.lean) have separate
Lean proofs. The combined algorithm and expectation bounds above
are written arguments.
