# Merging through a few bad gaps

[Moving cuts through blocks](BUFFERED_LAYOUT.md) uses three-block forecasts and charges rank only for exchanges reaching past an intervening block.

[Adaptive segmentation](SEAM_REPAIR.md) can charge a whole stretch
of high gaps once, using the minimum number of low-depth pieces.

Use the [public layout](LAYOUT_SLACK.md) of any matroid on n labels.
The deficit at a gap is the prefix rank minus the number of true
minimum-basis winners there. Let h count gaps with deficit greater
than k, and let F be the sum of all deficits. Neither the optimum
nor the locations of the h bad gaps are given.

**Theorem.** For every fixed k and ε > 0, if h ≤ n^(1−ε), exact
optimisation takes expected O(n) comparisons. There is **no bound on
the heights of the peaks**. Only the [depth scan](DEPTH_SCAN.md),
ordinary sorting and free structural computation are needed.

For example take a rank-m uniform block on 2m labels with the cheaper
half last, m of order n^0.9, and fill the remaining layout with
private pairs. The peak can be m and the area at least m². The theorem
uses no direct sum assumption. Even a single uniform matroid of rank
n/2 with the first n/2−m positions winning, then m losses, m wins,
and all remaining positions losing has this profile.

A second result below handles **bounded average deficit** provided
h ≤ n/(1+log* n)^ε, using the general repair bound. Removing the
condition on h remains open. Both results concern the final answer.

## One inequality for moving a cut

In a containing matroid let d(X) denote r(X) minus the number of
global winners in X. For A ⊆ X ⊆ D write e(X) for the analogous
deficit of X−A after contracting A and restricting to D−A. Then

    e(X) ≤ d(X) ≤ d(A) + e(X) + d(D).                         (1)

The first inequality is [interval monotonicity](LAYOUT_SLACK.md#why-errors-do-not-propagate-down-the-recursion).
For the second, every local winner survives releasing A in the
restriction to D, by diminishing returns. Exactly d(D) winners of
that restriction disappear when we admit the rest. Thus X has at
least |G ∩ A| plus the local winners in X−A minus d(D) global
winners. Substitute the ranks. No assumption on the order of labels
inside D−A enters (1).

**Merge rule.** Partition a parent interval into consecutive
children and solve their interval minors, always contracting all
earlier labels. Inside each child put its local winners first, in
any order, then its local losers. This makes every new internal
prefix locally tight. The new prefix sets need not be old prefixes.
By (1), their deficits in the parent are bounded by the sum of
the two child endpoint deficits in the parent. The parent endpoints
are tight in the parent and the remaining endpoints have deficit
at most their original global deficit.

Run the depth scan on the parent in this new layout with budget
2k. If successful it gives the exact answer. **Failure implies
that some internal child boundary was an original bad gap.** No
guess about which one is needed. In that case sort the parent and
run greedy. Child answers are used only to reorder, never forced.

## Random shifted grids

Choose integer b ≥ 2 and L ≥ 1 with b^L ≥ n. Start with singletons.
At level j from 1 to L merge the current intervals to spacing b^j,
using the same random offset modulo each spacing. More precisely,
choose a uniform integer below b^(L−1) and keep as boundaries the
internal gaps congruent to it modulo the new spacing. Always keep
the two ends. At the last level merge to a single interval. Early
termination at one interval is fine.

With old spacing s = b^(j−1), a given original bad gap is an old
boundary with probability 1/s. Its parent has at most bs labels,
including at the last level. So the expected total size of failed
parents at that level is at most bh, charging each to at least one
internal bad boundary. This uses no independence between levels.
The total expected comparison cost is

    O(L (13^(2k) n + b h log₂(2+n))).

For 0 < ε ≤ 1 take fixed L > 1/ε and b = max(2, ceil(n^(1/L))).
This proves the first result. Larger ε needs no change. All algorithms
are exact even outside the cost promise.

## An average bound with a much smaller saving in the bad gap count

Put H = 1 + log* n, P = H⁴. Use the written
[black-box repair calculation](../repair/REPAIR_FRONTIER.md) with the
[general solver](../general/FLOOD.md), as in the area bound. A mask with e
bit errors can be repaired in expected O(n + P e) comparisons.

This time use L grid levels up to spacing S = b^L, keeping the grid
even at the last level. Choose the offset uniformly below S. Return
the union of the interval answers as a prediction. At each retained
cut, splitting a parent changes at most twice the original deficit
in membership bits. By summing over the splits, the expected number
of wrong bits is at most 2F/S. Repair once. The resulting bound is

    O(L (13^(2k) n + b h log₂(2+S)) + n + P F/S).

For fixed ε > 0 choose integer L > 4/ε, b = ceil(H^(4/L)), at least
two. Then S ≥ P, log₂(2+S) = O_L(log₂(2+H)), and h ≤ n/H^ε gives
expected O_{ε,k}(n + F). In particular F = O(n) suffices under this
extra condition. The comparison cost of obtaining a layout is extra.
The result still holds with these bounds in expectation over an
initial layout, using fresh randomness for the grids.

## Choosing a gap without knowing the global winner count

Here is a deterministic use of (1), independent of the random grid.
Solve the interval minor on a window and divide its internal gaps
into three nonempty consecutive groups. Pick a middle-group gap x
minimising its deficit in the window, computable from that answer
without more comparisons. Then

    d(x) ≤ min_left d + min_middle d + min_right d.

Indeed take hidden minimisers a,c in the left and right groups.
The deficit at x in the smaller window from a to c is no larger
than in the solved window. That solved value is at most the global
middle minimum by the choice of x and interval monotonicity. Apply
(1) with a,c. This uses no special spacing of the groups. Paying
for the window solves is a separate issue.

[Lean](../../LinearMatroid/GapMerge.lean) checks the upper inequality and
the single-gap offset charge. The lower inequality is in
[LayoutSlack](../../LinearMatroid/LayoutSlack.lean). The algorithm and
expectations are written arguments. The [test](../../scripts/check_gap_merge.py)
uses the recursive scan with naive maxima, verifies the reason for
each fallback against global deficits, and checks the results against
greedy on binary instances.
