# Pay once for a label across a sequence of overlapping windows

[Overlap distance](OVERLAP_DISTANCE.md) charges the absolute error
in each predicted count of local wins. With two linear scans we can
instead pay for a wrong count **at most once**, however many windows
contain the label. An exceptional label that invalidates the interval
promise also costs only a constant. A separate counting lemma gives
a way to find many of the local answers in one batch.

Minimise on n labels with strict weights. Give x an integer interval
[a(x),b(x)] in 1,…,t. At i contract all expired labels (b < i),
delete all unborn labels (a > i) and call the active minor Mᵢ.

**Theorems.** For any k ≥ 1, in expected O(n log₂(2+k)) weight
comparisons, solve **every connected component of every Mᵢ** having
rank or corank at most k. In the same bound certify every label x
with such a component at some i in its interval where

* all expired labels are cheaper than x, and
* all unborn labels are dearer than x.

No interval promise is needed for these certificates. We do not
need to identify i or know which labels qualify in advance. Large
components elsewhere are unrestricted.

If b(x) < a(y) always implies x cheaper than y, and every active
component satisfies the bound, this solves the whole matroid.
For constant k this gives expected linear comparisons even for
quadratic total window size. As usual, unweighted work can be enormous.

## 1. Reading a label once

Let T be the cheaper labels than x. In an active window x wins
exactly if it raises rank over

    Fᵢ(T) = {y : b(y) < i} ∪ {y ∈ T : a(y) ≤ i}.

These sets grow with i. Thus the local wins of x are an initial
segment of its interval. More directly, if x wins locally and all
unborn labels are dearer than x, then T ⊆ Fᵢ(T), so x wins globally.
If x loses locally and all expired labels are cheaper than x, then
Fᵢ(T) ⊆ T, so it loses globally.

Among the solved windows for x take the **last win** and **first
loss** when present. These give the easiest two tests respectively.
Test the win against the minimum of the unborn labels at that time,
and the loss against the maximum of the expired labels at its time.
All requested minima are nested suffixes after grouping by start
time. All requested maxima are nested prefixes by end time.
Compute them by two scans in deterministic O(n) comparisons, then
use at most two more comparisons per label. Ignore empty tests by
taking their universal conditions as true.

For a legal order, every label has a qualifying time if all windows
are solved. One such time is the largest start among x and its cheaper
labels. The precedence promise puts this time inside x's interval
and forces every expired label to be cheaper than x.

For arbitrary matroids a sufficient preparation on every minor would
give intervals in expected linear comparisons with a constant
expected fraction of labels qualifying at bounded k. Contract and
delete the certified labels and repeat. Finding this preparation
remains open. It suffices to hit just the win test on actual winners
or the loss test on actual losers, which can be easier than satisfying
both time conditions.

## 2. Count distinct components without inspecting the weights

Complete each window to the whole ground by giving unborn elements
coloop status and expired elements loop status. Include a free matroid
at the start and a rank-zero matroid at the end. For every fixed x
and T avoiding x its marginal rank is nonincreasing through this
sequence, by the formula for Fᵢ. Equivalently these matroids form a
chain of quotients. The reversed dual sequence satisfies the same
condition, by complementing the marginal on the complementary context.

**Counting lemma.** In any such chain on n elements, at most
(2k−1)n distinct nontrivial connected component restrictions of rank
at most k ever occur. Count a restriction by its labelled ground set
and its rank function. The number of times it reappears is irrelevant.

Track a partition of the current nonloops into pieces of rank at
most k, each connected as a restriction. Start with singletons.
Pieces need not be full components. At each change of matroid:

1. On each old piece whose restriction changed, take its new
   connected components, dropping loops. Record the resulting
   nontrivial restrictions. Unchanged pieces stay intact.
2. For each current nontrivial full component of rank at most k,
   merge the pieces inside it if there are at least two, and record
   the result. This works because a connected restriction cannot
   straddle full components. A one-piece component has already
   been recorded. Leave pieces in all other components alone.

Write r for the sum of piece ranks and m for the piece count.
A changed piece loses at least one rank. Indeed rank loss between
the two matroids is nondecreasing under inclusion by the marginal
condition, and is positive on some subset of that piece. Its new
nonloop components have positive ranks summing to at most k−1.
A merge cannot increase summed rank by subadditivity. If c pieces
change, u nonloop pieces result from these changes and v merges
occur, the next values obey

    r' + c ≤ r,    u ≤ (k−1)c,    m' + c + v ≤ m + u.

Consequently the potential m + 2(k−1)r drops by at least u+v.
This pays for all records, starting from (2k−1)n. The proof
continues to work through long stretches with no cheap component.

Apply the lemma in both orientations. Singleton decisions are free.
Use [batched basis optimisation](../batches/BATCH_BASES.md) on
the recorded problems in each orientation, reversing the weight
order for the duals. Their sum of squared ranks is O(nk³), hence
the claimed O(n log₂(2+k)) cost. The lists of requests depend only
on the intervals and the unweighted matroid. Condition on any
earlier transcript and use fresh coins.

For fixed k there is also a direct deterministic scan. Go forward
through just the requested low-rank components, removing from each
any labels that have previously lost. They can never win later,
so the restriction preserves the answer. If all remaining labels
are independent take them for free. Otherwise, with j ≥ 1 new losers,
there are at most j+k candidates. Greedily take up to k successive
minima among candidates outside the current span. This costs
O(k(j+k)) comparisons. As each new loser is charged only once,
the total is O(k²n). Do the same backwards in the dual for low
coranks. This avoids any randomisation in the linear case.

The logarithm for **reporting all local answers** can be necessary.
Take a uniform rank-k matroid on k long labels covering times
1,…,k and k−1 short labels, one singleton interval at each time
1,…,k−1. Put all short labels first in time order, followed by
an arbitrary order of the long labels. At time i greedy takes the
cheapest k−i long labels for i < k. Their nested sets sort the
long labels. This argument concerns the local reporting task.
The global problem here is ordinary selection.

## 3. A decoder tolerant of incorrect intervals and forecasts

Let Z be any named exceptional set, A its complement. Require the
precedence promise only within A. Still use the original windows
including Z and the **actual** order, even in the local forecasts.
Write kₓ for the last local winning time, defaulting to a(x)−1.
Given arbitrary forecasts hₓ in [a(x)−1,b(x)], predict x in A by

    a(x) ≤ hₓ and no cheaper y in A has a(y) > hₓ.

One suffix-minimum scan suffices. Let e count labels of A for which
replacing hₓ by kₓ changes this test. In particular e is bounded by
the number of incorrect forecasts on A. The number of wrong bits
on A is at most

    e + λ(Z),     λ(Z) = r(Z) + r(A) − r(E).

Indeed take i to be the maximum start among x and the cheaper labels
of A. It is a valid time for x. With the true forecast the test asks
exactly whether x wins at i. Now

    T ∩ A ⊆ Fᵢ(T) ⊆ (T ∩ A) ∪ Z.

For the second inclusion, a retained label at or after x has end
at least i by the promise within A. Thus both the actual and decoded
bits lie between the greedy bits on M/Z and M restricted to A.
The latter two bases are nested and differ on exactly λ(Z) labels.
This pays once for all the different choices of i simultaneously.
Changing the forecast tests costs e more bits.

If Z is unknown and the minimum removal size is h, apply the
[comparison cover](../certificates/PIVOT_COVER.md) to all proposed
interval precedences to obtain E|Z| ≤ 2h in expected O(n) comparisons.
Predict arbitrarily on Z. Since λ(Z) ≤ |Z|, total expected bit errors
are at most E e + 4h. Trimming or padding to the right size gives
at most that many missed winners. Thus E e + 4 E h ≤ n/96 with
expected linear preparation on every minor suffices for exact
optimisation by [fresh repair](../repair/PREDICT.md). No independence
of forecasts and Z is needed. The extra scan is what permits the
improvement from absolute count error to wrong labels.

## Scope of verification

[Lean](../../LinearMatroid/WindowDecoder.lean) checks the marginal
monotonicity, time test, rank sandwich, aggregate error via the
connectivity identity and the potential calculation from the three
update inequalities. The construction of the partition and the
comparison algorithms are written proofs. The small binary checks
exercise [the decoder](../../scripts/check_window_decoder.py) and
[the component histories](../../scripts/check_window_components.py).
