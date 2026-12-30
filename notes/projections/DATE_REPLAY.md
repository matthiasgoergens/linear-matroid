# Learn many gaps in parallel and replay them in order

[Learning only the new directions](GAP_FLAGS.md) uses the rank profile after contracting guessed winners and charges for inversions between gaps.

[Winning gaps](RELEASE_GAPS.md) used one pass per gap in a group.
We can now use **one pass for arbitrarily many gaps** when the sum
of their prefix deficits is small. More generally each gap may start
from a summary learned in an earlier pass. We pay for repeated work
during learning, then remove all that duplication from the score.

For example, at d winning gaps with one new winner each, even if
all those directions survive to the end of those gaps, two passes
cost O(d√d) stored representatives, and h passes cost O_h(d^(1+1/h)).
Only d representatives enter the score. The comparison budget
allows O(n/log n) stored representatives **per candidate**, even
for an exponential menu. Other instances can have much cheaper
schedules by the rank formula below.

## The test

Use the notation of [the sample theorem](RELEASE_GAPS.md#sample-theorem).
Start with just one group. T is a basis in the projection Q. A date
x is a row of T. Write P_x for the rows strictly cheaper than x and
Y_x for all outsiders strictly cheaper than x. Use a sentinel 0
with both sets empty. Write r for rank in Q.

Choose dates including the row immediately following every gap
containing a winning outsider. Assign each chosen date a level
in 1,…,h, for fixed h. Its parent a(x) is the last strictly earlier
date with strictly smaller level, or 0. Charge

    c(x) = r(P_x ∪ Y_x) − r(P_x ∪ Y_{a(x)}).                    (1)

The quantities in (1) are hidden. The proposals only name dates
and levels, so there are at most (h+1)^|T| possibilities. We can
try every T ⊆ R and every schedule. Call d the true number of
winning outsiders in Q.

**Theorem.** In the release sample theorem take V to be the best
|T|−d with Σ c(x) ≤ A m, for any fixed A. Then expected O(n)
comparisons still certify at least E[V]/p − εn winners in expectation.
Here m = pn, p = K/ℓ, ℓ = ceil(log₂(2n)) and the log reference list
size is at most Dn/ℓ. As before K must be sufficiently large and
V is zero on sample overflow. The constants can depend on A,D,h,ε.

The same statement holds for groups on overlapping supports, using
their separate clocks, summing costs and subtracting the sum of local
losses. As before require exp(O(m)) plans overall. For connected
components all schedules fit because the row sets are disjoint.

## Learning the summaries

Process one level per pass, all its dates simultaneously. A date
stores a list L_x of new labels. Write H_x for the union of lists
along its parent path including itself. Initially H_0 is empty.
At x start over P_x ∪ H_{a(x)}. Scan all outsiders in a common
public order. At y, append it to L_x just if it escapes the span
of the current floor and list and y is cheaper than x.

On the genuine path H_x together with P_x spans exactly the same
flat as P_x ∪ Y_x. Indeed the parent preserves its flat after
enlarging the row prefix, and the scan covers every cheaper key.
Each append raises rank. Hence |L_x| = c(x), regardless of scan
order. This also holds at extra dates.

## How one comparison serves many dates

There is just **one visit per label per level**, across all plans.
For a plan visiting y, list all open tests on y in decreasing
threshold order. The replies form a positive prefix. Within this
level the lists being updated belong to separate dates, so an
append to one cannot change another test on this visit.

Use the [branching learner](ORDERED_RELEASE.md#branch-on-comparisons-we-did-not-make)
with the following changes. Cap training at floor(A m) appends
per path, retiring a path of score zero if it would exceed the cap.
Keep retired weights frozen. At the start of a visit normalise
total weight to one and keep the same units until it ends.

1. Each unfinished state proposes its next threshold. Sort these
   proposals from dearest down. At mass τ = p/2^(b+2), probe the
   final threshold of the shortest prefix attaining τ.
2. On success advance each prefix state by one hit and halve its
   current weight. Reinsert those states with remaining tests.
   Use their **reduced** weights in the next probe. Repeat.
3. On failure the probed state and all later states are finished.
   The unresolved states before it have total mass below τ. If
   there was insufficient mass for a probe, all unfinished states
   are unresolved.
4. At each unresolved state branch on the number j of additional
   hits, giving that child 2^(b−j) times the current weight. Count
   one skip, regardless of j. Truncate at the first retiring child.

The total child multiplier is at most 2^(b+1) by a geometric sum.
Thus, if v is the sum of successful prefix masses on this visit,
the total multiplier is at most

    1 − v/2 + p/2 ≤ exp((p−v)/2).

We can include the one hit that causes retirement in the budget.
After training, replay below and run one ordinary validation pass
as in [gap validation](RELEASE_GAPS.md#simultaneous-learning-and-validation).
Cap validation separately at |T| new appends, retiring at zero
score. Count just the training and validation appends that halve
weight, including guessed hits in the exponent. Their total per
path is bounded by B = floor(A m)+1+2m. The replay is free.

For L initial states, after (h+1)n visits the total weight is at
least 2^(−B) by following one child per initial state. A path with
s skips has weight at least 2^(bs−B)/L. The upper bound is
exp(((h+1)m−Σv)/2). Thus Σv = O(m), and s ≤ ηm on every path
for sufficiently large fixed b. At most (h+1)n + Σv/τ probes are
needed. In particular there is no cost per negative date test.

## Replay and validation

Now ignore the levels. In increasing date order start each date
over P_x and **all previously retained representatives**. Scan
only L_x and retain independent additions. This is free. On the
genuine path, at the preceding date u all cheaper outsiders were
covered. The new floor therefore spans the parent floor. Each
discarded list element was already covered there or by retained
additions. All retained labels are cheaper than x. Consequently
the new span is again precisely cl(P_x ∪ Y_x), this time paying

    r(P_x ∪ Y_x) − r(P_x ∪ Y_u).

This counts exactly the outsider winners in the gap before x
when every winning gap is scheduled. Indeed all outsiders in
intervening unscheduled gaps lost, so they add no rank over
P_x ∪ Y_u. The scheduled gap then starts with exactly the true
greedy prefix span. The first date uses u = 0. Every winner is
covered by its own price and exactly d representatives survive.

Use these representatives as seeds in the final validation pass.
No true hit remains by the local winner substitution in
[gap learning](RELEASE_GAPS.md#the-genuine-path). On arbitrary
paths subtract all retained seeds, new validation hits and skipped
validation labels from |T|. As there, this is a valid lower bound
on sampled row winners. Pick the highest score, solve that one
release and amplify. The genuine eligible path scores at least
V−ηm. The [same-sample estimate](RELEASE_SCREEN.md#cashing-out)
proves the theorem.

## Transfer from before sampling

For any X ⊆ B work first on M/(B−X), with X as rows. If some
h-level schedule there has

    Σ c(x) ≤ C n/ℓ,

we can compete with |X| up to εn in expectation, taking the best
such X and listed B. Indeed d ≤ Σ c(x) by replay. Further contract
X−T where T = X ∩ S. Outsider winners can only disappear. Move
each date x to the next retained row at or after x, dropping it if
none exists. Merge dates by taking the minimum level. This covers
all surviving winning gaps.

**The new bill is at most the old bill plus d.** For each merged
date z choose an original x attaining its minimum level. Its old
parent, if real, mapped strictly before z since its level was
smaller. So the new parent reaches at least that far. In original
coordinates the new floor includes X−T, every row before x and at
least Y_{a(x)}. By diminishing returns adding Y_x costs at most
the old c(x). The additional outsiders between x and z cost at
most the original outsider wins there, since the floor now contains
or spans every original predecessor up to x and contains every
intervening row. These extra intervals are disjoint. This proves
the bill and allows A = 2C/K or any larger constant. Choose K
large to absorb d/p and the other errors.

This applies componentwise to direct sums. If components split
under contraction, keep the inherited clocks temporarily, then
restrict them to each child by mapping dates to the next child
row. Alternatively use one group per original component when the
partition is supplied. For a split with hidden original components,
mapping within a child can add at most that child's wins by the
same disjoint-interval argument, as parent bills add across the
direct sum. This last extra d is harmless.

## Reading the condition

* At one level (1) is the prefix deficit just before x. In the
  [rank profile](../exchanges/RANK_PROFILE.md) this counts improving
  intervals alive there. Bounded **average** deficit over winning
  dates suffices if d = O(n/ℓ), with no bound on their number.
* At any level (1) counts exactly those intervals alive before x
  whose outsider arrived since the parent cut. Subtract the two
  rectangle counts with the same row suffix. Thus a long-lived
  direction need not be purchased at every date.
* For g nonempty winning dates, set b = ceil(g^(1/h)) for g > 0.
  Number the dates from 1. At level one take multiples of b^(h−1),
  then the remaining multiples of b^(h−2), and so on. At each
  level each outsider win lies between parent and date at most b
  times. Thus the bill is at most h b d. With one win per date
  and all intervals still alive, one level costs d(d+1)/2.
  Two levels cut this to O(d√d).

## Sharpness for a single clock

In binary coordinates take unit rows e₁,…,e₂d in that price order.
Immediately before row i, for 1 ≤ i ≤ d, put eᵢ + e_{d+i}.
Every outsider wins, the first d rows win and the last d lose.
All first d dates are mandatory. At each such date i, the last d
coordinates show that (1) is exactly i−a(i), taking a sentinel
parent to have index zero. Extra dates after d cannot help.

**Every h-level schedule costs Ω_h(d^(1+1/h)) on this clock.**
Induct from the triangular one-level cost. In the last half of the
dates, each level-one date costs at least d/2. If there are at least
d^(1/h) of them we are done. Otherwise they leave at most
1+d^(1/h) runs with total length Ω(d) for sufficiently large d.
Move each external parent to the start boundary of its run, only
reducing the cost, and subtract one from all remaining levels.
The induction hypothesis on runs of lengths s gives a lower bound
proportional to Σ s^(1+1/(h−1)). Convexity gives the claimed power.
The constants can be reduced to cover all smaller positive d.

This is a limitation of a single clock on fixed rows. The example
itself splits into triangles, and separate clocks take linear total
bill. Contracting the last d rows also collapses the prefix deficits
on the first d dates to one. Even connecting the whole example by
adding a last outsider equal to the sum of all rows preserves the
single-clock lower bound. Its fundamental support meets every
triangle, and it is too late to affect any of the dates. It remains
open how to choose references and local projections in general.

[Lean](../../LinearMatroid/DateReplay.lean) proves span replay on
larger floors, the exact local rank bill, its decrease on larger
floors and the geometric branching sum. The full algorithm,
transfer and asymptotics are written arguments.
[Finite checks](../../scripts/check_gap_replay.py) test exact
paths, replay and merged clocks, not learner weights.
