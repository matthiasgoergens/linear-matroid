# Keep retired chunks in the next comparison problem

The [price-block algorithm](PRICE_BLOCKS.md) can double its error
budget each round by forcing the retired labels in a minor. We can
keep the old labels at one key per retired chunk. A neighbouring
piece protects the retirement even after that piece itself retires.

## Result

Partition n labels into g nonempty blocks. Use the true strict
cheap-first order and minimum basis G. Call b → y an arrow if b
is a winner, y a loser and G−b+y is a basis. Ignore any t labels
and their incident arrows. On the remaining **clean** labels suppose

* the winners of each block form a cheap prefix within the block,
* on every arrow b → y, b is cheaper than every clean loser in y's
  block, and y is dearer than every clean winner in b's block.

These are conditions on this one input. The algorithm needs the
blocks but neither the exceptions, t, nor any promise on minors.
Clones satisfy both conditions with t = 0 by permutation symmetry.
The [two local solves](PRICE_BLOCKS.md#what-the-two-solves-buy) can
also prepare blocks from one price hitting all crossing exchanges
per block, at their additional cost.

Put H = 1 + log* n, L = ⌈H log₂(2H)⌉ and A = ⌈log₂(2L)⌉.
There is an always correct algorithm using expected

    O(n + g L A³ + t L A²)                                      (1)

comparisons. This gives linear comparisons from a single grouping
with g = O(n/(L A³)) and t = O(n/(L A²)). Structural computation
is free. For fixed ε > 0 prediction alone costs

    O_ε(n + g L) comparisons for at most εn + O_ε(t+g) wrong bits. (2)

In particular, on every two-basis input it would suffice to prepare
g = O(n/L) groups with sufficiently few linear exceptions in expected
linear comparisons. Use (2), [shared padding](../structure/SHARED_PADDING.md)
and [ticket replay](../repair/TICKET_REPLAY.md). For the g error
term here use L tending to infinity and sort bounded sizes.
This preparation is open. In contrast to [group prices](GROUP_PRICES.md),
we need no assignment of group prices monotone along all exchanges.

## Algorithm

Initially every label is live. Each round use two orientations,
primal cheap first and dual dear first. Call winners in the current
orientation positive. Conditions are identical by duality.

In each block with a live labels put h = floor(a/16). Separate the
first h, the next h, the last h and the penultimate h live labels,
and the remaining middle, in true order. Only the sets are needed.
These five pieces work in both orientations. In each orientation
advance every live label to the minimum of its piece. Advance every
retired label to the minimum **of its own retirement chunk**.
Retain these chunks separately forever. Break ties publicly. Compute
the greedy answer for this proxy on the **entire original ground**
in the given orientation.

Let v be the number of proxy positives among the a live labels of
the block. If 4v ≥ a in either orientation, choose one qualifying
orientation. Retire the first h live labels in that orientation as
one chunk, predicting them all positive. At h = 0 this has no effect.
Retired labels keep their guesses. Their keys in both orientations
can be saved once. After J rounds fill all remaining bits arbitrarily.
For (1) repair on the original problem.

## What makes a retirement safe?

For analysis fix all exceptional labels correctly by contracting
winners and deleting losers. This clean minor has answer G restricted
to clean labels and precisely the induced arrows, by lifting bases.
In either orientation compare the full proxy answer to the greedy
answer of this minor on the **same restricted proxy order**. Keep
the old timestamps even when their suppliers are exceptional.
On clean labels the answers differ on at most t bits. Indeed fixing
one element according to its current greedy bit changes no other
decisions, and changing that fixing changes at most one other bit
by the unit rank difference and diminishing returns. This comparison
always starts afresh from the full problem.

Call a retirement good if every clean label among the first 2h is
truly positive in its chosen orientation and there is a clean label
in the second h. Such a label is a guard. Ignore empty retirements.

1. **A donor supplies the first condition.** Suppose any clean label
   y beyond the first 2h wins in the clean proxy. If an earlier clean
   x in the first 2h were a true loser then so would y be. Every
   fundamental blocker of y in the clean minor is strictly cheaper
   than x by the arrow condition. Its proxy key is no later, whereas
   y's piece minimum is later than x. Thus y was already spanned,
   a contradiction.
2. **At most 6t labels retire in bad chunks per round.** In one
   orientation, if there is no such donor, all but 2h of the v
   votes come from exceptional labels or disagreements on clean
   labels. Since v ≥ a/4, at least h such charges are available.
   Summed over blocks this costs ≤ 2t. If the second h has no
   clean label, charge h exceptions there, at most t more. Sum
   both orientations.
3. **A good chunk costs nothing in the opposite clean proxy.** In
   that orientation its guard is a true loser strictly earlier
   than the entire chunk, including its exceptional labels. Every
   clean member is a true loser. Every fundamental blocker is
   strictly earlier than the guard, hence its advanced key is
   strictly earlier than the chunk minimum. No clean member wins.
   This holds in every later round irrespective of where the guard
   itself went. Protection is asserted only in the clean minor.

## Counting progress

Write m for the live size, m' for the next size, B for previously
retired bad mass, V for total live votes over both orientations.
The two full answers have sizes summing to n. In the two clean
answers each retired good label contributes at most one, and a
bad label at most two. Allowing t exceptional labels and t changed
bits per orientation gives

    n ≤ V + (n−m) + B + 4t.

If u live labels are in qualifying blocks then 2V ≤ m+3u since
unqualified blocks get less than half their size in total votes.
Also u ≤ 16(m−m') + 15g. Consequently

    48m' ≤ 47m + 45g + 2B + 8t.

Since B ≤ 6Jt throughout, at the end there are at most
(47/48)^J n + 45g + (12J+8)t live labels. Retired errors cost
at most another 6Jt+t. This is the additive error bound.

The same proof allows proxy answers that are bases with at most
D wrong bits each round **summed over both orientations**, relative
to their exact proxies. Add D to the 4t in supply and to the 6t
in the bad mass bound. Final errors increase by O(JD).

## Comparison bill

Selection and scans cost O(m) per round. At round j the number of
keys per proxy is ≤ (5+j)g since old chunks are retained. In (2)
choose J a large constant depending on ε and D a sufficiently small
constant times n. The [grouped predictor](../general/GROUP_FUTURE.md)
on k keys of total multiplicity n costs O_ε(k H log₂(2Hn/k))
comparisons. This is O_ε(n+kL) since H log₂(2x) = O(L+x)
for x ≥ 1. Thus (2) follows.

For (1) choose J = ⌈48 ln(2LA)⌉ and use exact proxies. The
[hybrid passes](../repair/HYBRID_PASSES.md) with zero forecasts cost

    O(k H log₂(2H+n/k) log₂(2+n/k))

per call. With x = n/k this is O(k L A + n/A). Indeed for x ≤
(2L)^4 both logarithms are O(A). Above this cutoff use
log₂²(2+x) = O(√x) and HA = O(L). Summing over J = O(A) rounds
gives O(n + g L A³). The live size recurrence bounds the scans by
O(n + Jg + J²t). The remaining O(n/(LA)+g+At) errors cost
O(n + g LA + t L A²) by [single-use repair](../repair/PRICE_ROUNDS.md#starting-rate).
This proves (1).

[Lean](../../LinearMatroid/GuardChunks.lean) checks protection from
the support condition, the donor arithmetic, progress and geometric
iteration. The comparison algorithms and charging argument are
written proofs. The [checker](../../scripts/check_guard_chunks.py)
tests the clean-minor argument, retired protections and recurrence
on interleaved binary examples, including hidden exceptions.
