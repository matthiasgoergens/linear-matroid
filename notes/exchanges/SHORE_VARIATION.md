# A linear total prediction error across projected solves

[Forecast flips](SHORE_FLIPS.md) reduce each direction after one
projection to at most 2m adaptive maximum searches. The same total
query bound holds across selective batches.

Let W be an m-label cover of the possible exchanges under P, m > 0.
Use the notation and comparison model of [adaptive deadlines](SHORE_ROUNDS.md).
Keep one forecast v from a public P-extension and write U(x) for the
W predecessors of x. Put L = ⌈(1+log* m) log₂(2+2 log* m)⌉.

**Theorem.** In one direction, let g₀,…,gₜ be the successive projected
greedy vectors under the selective rule below, always in the same
unknown W order. Then

    Σᵢ ‖gᵢ₊₁ − gᵢ‖₁ ≤ 2m.

This holds on each input, for arbitrarily many updates. The initial
solve still costs O(m L) expected comparisons. Across both directions
with at most t updates each, the whole optimisation costs expected

    O(m (1 + t + L log₂(2 + min(t,L)))).

The [previous method](SHORE_ROUNDS.md) pays O(m L) per solve.
The new rule can use more passes. A common upper bound for both
is the longest original P-chain of individually possible outside
forecast mistakes of one polarity with strictly growing nontrivial
prerequisite sets, maximised over both directions. Here a set is
nontrivial if nonempty and without a public greatest member. One
can start with a static batch of known maxima and exclude their
sets from this chain bound as well, paying for the batch once.
This allows a static choice aimed simply at shortening long chains.

## The selective rule

Work in the forward direction. For every chosen deadline on x, force
x into all lifts whose trace contains U(x). To impose this as an
implication, learn the last member of U(x), or force unconditionally
for an empty set. Initially schedule all labels with trivial sets
and any chosen static sets. Keep these requirements permanently.
The forecast v is unchanged even when comparison information grows.

After each projection let Q be the strengthened cover order and T(I)
the greatest tight lift of a Q-ideal I. Write Jₓ for the Q-downclosure
of U(x). Schedule an outside label x exactly when

* x is missing from T(Jₓ), and
* every predecessor y of x with U(y) strictly smaller by inclusion
  than U(x) is already in T(Jₓ).

The second test concerns outside predecessors. All W predecessors
are present automatically. Apply both tests before the batch.
Labels with the same U can get different answers. Learn one maximum
per distinct scheduled set, reusing any already known.

If x is scheduled, every predecessor still missing from T(Jₓ) has
the same U and also passes both tests. A first missing label at or
below x is thus exposed with that same U. This bounds the number of
searches by 2m via [the common pivot](SHORE_ROUNDS.md#a-pass).
Conversely if any label is missing at a trace containing its
prerequisites, it is missing at its own least trace by monotonicity.
Choose a P-minimal such label. Every predecessor is present at its
least trace and hence also at the chosen trace, so the batch is
nonempty. Thus stopping is exactly the earlier stopping condition.

For the pass bound, start at an exposure in the last nonempty pass.
If x is absent at some eligible trace, it was absent at its least
trace in the preceding pass, by growth and monotonicity. It could
not have been scheduled then. Hence some predecessor with strictly
smaller U was missing there. A first missing label at or below that
predecessor was exposed there. Repeat backwards. All these exposed
labels are possible forecast mistakes since insertion increases
slack. Unlike the earlier backwards chain, the witnesses here may
use different traces.

## Charge to one fixed order

Fix the true W order for analysis. In its **early order** insert
each outside label just after its last W prerequisite, breaking ties
by a public P-extension. Let H be this legal order's greedy basis.
By [dot matching](EXCHANGE_COVER.md), at most m of H's members
were forecast losers. We charge only to those members, using the
same H in every pass.

Consider one update from projected slack h to h'. Restrict both to
the true W prefixes. For successive prefixes I,J, let B be the new
greatest minimiser at I and A the old greatest minimiser at J.
Use s = rank − v. The intersection is feasible for the old problem
at I. Submodularity gives

    h(I) + s(A ∪ B) ≤ h(J) + h'(I).

The union meets all old deadlines at J. It also meets each new
deadline that already fired at I. Complete the union by inserting
the missing newly scheduled labels whose deadlines first fire at J,
in P order. No extra insertions are needed. Indeed for such an x
we have Jₓ ⊆ J. Every predecessor with smaller U was already in
T(Jₓ) ⊆ A. A predecessor with equal U missing from A must also
be missing from T(Jₓ), hence is scheduled in the same batch.

At insertion the W trace is exactly J. By [locality](SWAP_COMPONENTS.md#exact-final-round)
the rank increment equals x's bit in H. Thus the increase of s is
at most one for a member of H predicted to lose, and nonpositive
otherwise. Let b(J) count scheduled members of H predicted to lose
with this firing prefix. The completed lift is feasible, giving

    (h'(J) − h'(I)) − (h(J) − h(I)) ≤ b(J).

The left side is a coordinate of the change in g. The coordinates
sum to zero. No new requirement fires at the empty prefix, and the
full trace always admits the full set of slack zero. Thus the
absolute change sums to at most twice the sum of b. Each label is
scheduled at most once. Summing over the entire run proves the
theorem.

## Repair cost

Use the last g as the forecast in [count repair](../repair/ROOT_REPAIR.md)
for the new integer submodular projection on the strengthened
order, adding the same modular shift to both forecast and target.
The theorem there needs no advance error estimate. For an update
of absolute error k ≤ m its bound is

    O(m + L k (1 + log₂ min(L,m/k))).

Use the linear term alone at k = 0. At k > m use the square-root
bound O(m + L √(mk)), needed at most once per direction. Among
the remaining updates the k terms sum to at most 2m. The logarithmic
terms sum to O(m log₂(2+min(t,L))) by concavity of k log₂(m/k)
and the separate cap log₂ L. To see the first estimate explicitly,
for positive total K, normalise the errors by K. Their entropy is
at most log₂ t, and K log₂(m/K) is bounded above by O(m).
Each maximum batch costs expected O(m). Include both initial solves
and the final ordinary solve on at most 2m labels.

## Why indiscriminate grouping can change much more

Here is a family where the original same-set rule of SHORE_ROUNDS
has Ω(m^{3/2}) total absolute change. This is a lower bound on that
accounting, with no comparison lower bound implied.

Choose t ≥ 2 and k = t². Use k+t+1 independent clock labels in W,
numbered from 1. A date j means the first j labels are prerequisites.
For each chain of length r below include a separate uniform rank-r
component consisting of that outside chain and r private W rows.
The clock labels are coloops. Distinct chains are independent, so W
covers all possible exchanges. Forecast W first. Choose the actual
W order with the clock in numerical order before all private rows.
All chains have strictly increasing dates.

* The long chain has dates 2,3,…,k+t+1.
* Chain i for 1 ≤ i ≤ t has i−1 initial dates 2,…,i (none at i=1),
  then date k+t+2−i.

Thus m = k+t+1 + k+t + t(t+1)/2. Use just the stipulated initial
free deadlines, without proactively simplifying the components.
In a component the lift must take the prefix through the last
fired scheduled label. It takes no further labels unless already
spanning, in which case it takes all eligible ones. This follows
by minimising rank minus the number of included rows. Since dates
increase, a fired deadline with index j implies all earlier labels
are eligible. The **first unscheduled** member of each unfinished
chain is exposed at its actual clock date. In this construction
through round t no member later than that first gap can be exposed.
In the short chains all scheduled members form a prefix. In the
long chain they form a prefix and a suffix. Before the suffix fires
only the first gap can be exposed, and as the suffix fires every
eligible member is forced or already present. Saturation cannot
create an exposure.

At update i through t the exposed dates are i+1 and k+t+2−i.
The latter comes from short chain i. Under indiscriminate grouping
it also forces a new member of the long chain, **earlier** than the
one forced on the preceding update. At this clock date the old
long-chain increment was zero and the new one is at least k−i,
since all intervening labels are dragged forward. The short chains
cannot cancel the increase there. Summation gives Ω(kt). The
selective rule leaves that long-chain member alone because earlier
labels with different dates are still missing.

## Checks

[Lean](../../LinearMatroid/ShoreVariation.lean) checks the
intersection/union inequality with a completion budget, the local
predecessor implication and conversion of signed coordinate bounds
into the absolute error bound. The scheduling, identification of
charges with H and comparison complexity are written arguments.
The [rank-table checker](../../scripts/check_shore_rounds.py) runs
both rules over 2,552 cover orders and checks each selective change
against its actual early winners. The [uniform-family checker](../../scripts/check_shore_variation.py)
computes increments directly from the chain prefixes through t = 64.
At t = 64 the first 64 updates have total changes 528,576 and 4,288
respectively, for m = 10,401.
