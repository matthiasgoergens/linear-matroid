# Learn the new directions at a gap

[Representatives inside dense flats](CLASS_SCALE.md) guesses a merge-tree colour to replace a winning outsider without finding the cheapest label.

[Date replay](DATE_REPLAY.md) may learn the same direction at many
dates. We can isolate the **new** directions by contracting some
extra elements during each test. With a suitable sequence of
contractions even a single pass can learn exactly one representative
per loss, regardless of how long each direction survives.

The useful parameter now is nesting between *different* gaps.
There is also a price for tolerating some nesting within a pass.
We can compute the whole argument on a minor of rank equal to the
number of losses. This makes the choice of auxiliary basis flexible.

## Throw away the winning rows for training

Use the [sample theorem](RELEASE_GAPS.md#sample-theorem), one group
for simplicity. In a plan with projected matroid Q and basis T,
guess the exact set W of winning rows. This takes at most 2^|T|
choices. Write d = |T|−|W|. For the moment assume the guess is right.
Work in

    N = Q/W = M/(B−(T−W)),

ignoring T−W in the outsider scan. These ignored labels are losers.
The greedy outsider winners J are unchanged. Indeed contracting
winners preserves all other winners by independence of the whole
winning basis and the prefix span identity. Equivalently each
earlier prefix is spanned by its greedy winners, and later members
of W are independent over that prefix. In particular the outsiders
span rank d in N.

Use the sorted W as a clock. Index the gaps 1 through |W|+1 by
the next row, with a final positive infinity sentinel. Let Y_i
be all outsiders through gap i, Y_0 empty. We want a basis H of
N consisting of outsiders such that

    H ∩ Y_i spans Y_i in N for every i.                         (1)

This allows arbitrary tie breaking within a gap.

**Why (1) suffices.** Let P be the W rows preceding gap i.
In Q the elements W−P are independent over P ∪ Y_i, as is clear
by extending the true greedy prefix with later winners. Thus
equality of ranks of H ∩ Y_i and Y_i after contracting W gives
equality already after contracting P. This is the
[projection lift](../../LinearMatroid/ProjectionLift.lean).
Every outsider is therefore spanned by H and strictly cheaper rows
in Q. The ordinary validation pass with H as seed adds nothing.
On wrong guesses it still gives a valid lower bound. Always cap
the seed size at d by rejecting larger outputs, and retire invalid
plans. Validation uses T on the original clock, including T−W.

## A table in the smaller matroid

Choose any public ordered basis of N. It can be T−W, in any
public order, or use other labels. Let F_c consist of the first
c basis labels, 0 ≤ c ≤ d. These nested sets are a flag.
An exponential menu of flags with log size O(m) is also allowed.
Use r for rank in N. Define

    a_i(c) = r(F_c ∪ Y_i) − r(F_c ∪ Y_{i−1}).

By diminishing returns a_i decreases weakly, dropping at most
one per step. Put a dot (i,b) at each drop from b−1 to b.
Summing over i telescopes to d−c, so each b occurs exactly once.
There are d dots, and a_i(c) counts those at i with b > c.
This is the [rectangular rank profile](../exchanges/RANK_PROFILE.md)
with gaps in place of individual outsider prices.

Assign each dot to one of h passes, h fixed. At the same gap
process larger b first, allowing ties of pass number. In a pass
k visiting gap i take the whole nonempty batch assigned there.
Its marker b is the **smallest** endpoint of this batch. Charge

    e(i,k) = number of dots (j,v) with j < i, v > b,
             assigned to pass k or later.

Set E = Σ e(i,k). The algorithm sees neither the dots nor their
assignment.

**Theorem.** In the sample theorem take V to be the maximum
|T|−d over plans having such an assignment with E ≤ A m, for a
fixed constant A. Expected O(n) comparisons certify at least
E_random[V]/p − εn actual winners in expectation, with the same
overflow convention and parameters as in date replay. Here m=pn
and p=K/ceil(log₂(2n)). The training path needs at most d+E
appends and the validated seed only d. No bound on the number of
gaps per pass or on the sum of prefix deficits is needed.

For example assign a dot to one plus the maximum pass among
earlier gaps' dots with strictly larger endpoint, using zero for
an empty maximum. This respects the within-gap rule. It gives
E=0 with h the longest strictly decreasing sequence of endpoints
at strictly increasing gaps. Capping pass numbers at h gives
a test even for deeper profiles, with the displayed charge.
With one pass, at most one unit is paid per inverted pair of
dots from different gaps, sometimes much less.

## Why the guesses are cheap

For each pass send the subset of gaps visited and the subset of
row indices used as markers. Pair them by sending, in reverse gap
order, the number of still unpaired larger markers before removing
the current marker from the sorted pool. This counts inversions in
the marker sequence. Each such inversion is charged in e(i,k) at
the later gap, since the earlier marker is itself a dot in pass k.
Unary coding with terminators therefore takes at most E+d extra
bits across passes. The two masks per pass cost O(h(|T|+1)).
No other dots need be named. This gives exp(O(m)) schedules in
all, including the choices of W and T.

## The scan and the bill

Write H_i for the labels appended at i in completed passes.
They need only belong to Y_i, not necessarily to gap i. Initially
all lists are empty. At a visit (i,k) with marker b set c=b−1.
Start with

    F_c ∪ ⋃_{j ≤ i} H_j.

Scan all outsiders. If y is not yet spanned, ask whether it
belongs to Y_i and append on success, using the new label in
this visit immediately. Different visits of the same pass use
frozen old H_j and separate new lists. Merge after the pass.

All tests are comparisons of one label to a sorted row, or free
sentinel tests. The [positive-prefix learner](DATE_REPLAY.md#how-one-comparison-serves-many-dates)
handles these simultaneous visits in one scan per pass, branching
on skipped answers. Use cap floor((2+A)m) on training appends.
Here is why the cap suffices on the genuine path.

For each gap j let t_j be its last completed cutoff, initially d.
After that visit, Y_j is covered by F_{t_j}, the earlier Y_{j−1}
and H_j. Indeed all earlier lists came from Y_{j−1}. The initial
claim follows from F_d spanning N.

At any query cutoff c, add the old lists H_j in chronological
order over F_c. The contribution of H_j is at least

    a_j(max(c,t_j)).                                          (2)

Enlarge its floor to F_{max(c,t_j)} ∪ Y_{j−1}. Its contribution
can only decrease, and now equals the displayed quantity by
coverage and H_j ⊆ Y_j. Consequently the number of fresh appends
at i is at most

    Σ_{j ≤ i} [a_j(c) − a_j(max(c,t_j))].

Indeed the final rank is r(F_c ∪ Y_i), whereas (2) lower bounds
the starting rank above F_c. The term j=i is exactly the batch
size. For j<i we count dots above c whose endpoints have not been
processed yet, exactly e(i,k) in total. This proves the bill.

## Replay

When all visits are complete, (2) at c=0 gives the entire
a_j(0) for each gap, including empty gaps. Thus the union of
lists through i spans Y_i. Read the lists in chronological order
and retain independent additions in N. This costs no weight
comparisons. At every gap the retained prefix is a subset of Y_i
of full rank there, proving (1). Use the validation and cash-out
of date replay. The representative count on the genuine path is
exactly d, even when training had duplicate charges.

## The previous worst case and a complementary test

In the [single-clock example](DATE_REPLAY.md#sharpness-for-a-single-clock)
the winning rows are the first d units. After contracting them the
outsiders are the remaining d units in order. Take the losing rows
in their price order as flag. The dots are (i,i), so one pass costs
d appends instead of d(d+1)/2. The optional final connecting label
does not change any of these ranks.

At the opposite extreme N restricted to the outsiders could be
uniform. The table for a generic disjoint flag may be completely
reversed. Here there is a different cheap test. Guess the last
gap i contributing rank. Suppose there are at most C m nonloop
outsiders in Y_{i−1}. Collect **all** of them with one threshold
per label and the branching scan, capping hits at floor(C m).
Guess the subset of this pool that consists of actual winners,
then extend it in N by scanning Y_i, taking independent additions.
All earlier prefixes are covered by the guessed subset. Y_i spans
N and the extension gives (1). In rank zero use the empty seed.

There are exp(O(m)) branches at the subset step. The first scan
has O(m) skips on every path by the usual mass bound, so its binary
branching also fits. Reset weights for extension and validation.
In particular it suffices that every proper flat of N contains
O(m) nonloop outsiders. For uniform restriction at most d−1 can
occur. This condition concerns the projected matroid, and does
not imply a sparsity condition on the original matroid.

## Limits and checks

The theorem concerns the **sampled** projections. Contracting more
rows can change the profile, so bounded nesting on an unsampled
reference is not assumed to survive. We do not have a construction
giving cheap flags or small proper flats on all useful projections,
or a universal way to find a useful reference list.

[Lean](../../LinearMatroid/GapFlags.lean) checks (2), its cumulative
rank step and lifting projected ranks under the prefix separation
hypothesis. The scheduling, code, probability and comparison proofs
are written arguments. [Binary checks](../../scripts/check_gap_flags.py)
test the actual ranks, bills, chronological replay and lifting on
genuine paths. They do not simulate the weight update or skipped
transitions.
