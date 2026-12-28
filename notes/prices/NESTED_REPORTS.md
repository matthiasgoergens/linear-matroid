# Hard nearby replies must nest at both ends

[Date histograms](DATE_FRONTIER.md) also exploit forced order
between distant arms, even with arbitrarily many ties.

The [crossing report argument](CROSSING_REPORT.md) forced decreasing
retirement thresholds. By finishing one row before touching the next,
we can require **strictly increasing lower bounds as well**. In fact
the number of possible trigger dates must drop by an enormous factor
at each step. This is a different public experiment, so we do not
assume it produces the same residuals as the sweep.

Let H = 1 + log* n, c = ⌈log₂(16H)⌉, d = 2^16 and K = 2^(dc).
Use the [hidden closing blocks](../general/FLOOD.md#1-the-hidden-plan) and
their dates, the numbers of anchors at or before the triggers.

## Experiment

Keep the same prediction traversal, cutoff, sample, header and final
weighted search as in [rollback](ROLLBACK.md). Replace the sweep by
one pass of [sequential posterior bins](../general/LATE_FLOOD.md#the-public-experiment).
Use any public row order, possibly adaptive. Just before each row,
partition its slots using their conditional probabilities given the
public past. Isolate atoms heavier than δ = 2^(−(2^20)c), and greedily
pack each remaining run into maximal consecutive bins of mass at most
δ. Include zero-mass slots. There are O(1/δ) bins because adjacent
bins have combined mass above δ. Find the correct bin in O(c)
comparisons. Fix a deterministic binary search so the bin determines
the entire reply. Anchors have known singleton slots from the start.

An ordinary nonanchor closed outsider y in a block of date s has
slot below s. Call it residual if its bin [l,h] satisfies l < s ≤ h.
The bin then has mass at most δ. As before we can reconstruct the
plan after this pass with one mask and unseen counters on residuals.
For every other ordinary outsider enter at a block of date t if
h < t. An outsider crossing out of the block has slot at least t
and cannot enter. At its own block an unmarked ordinary outsider
has h < s, so it must enter. Triggers and geometric exceptions use
the header and exception message as before.

## Necessary condition

Count distinct positive trigger dates at the current node in the
range (l,h], writing the count as m(l,h). A residual has positive
count. If the usual expected repair budget fails, then **except for
less than a 2^(−24) fraction of residuals by expected count**, every
residual y satisfies the following simultaneously for each earlier
label z within exchange distance d inside its block. This includes
winners. Let [a,b] be z's bin.

* Either the bins are disjoint, with b < l or h < a,
* or a < l < s ≤ h < b and K m(l,h) < m(a,b).

In particular nearby earlier residuals cannot be disjoint since
both bins contain s. On any chronological sequence of remaining
residuals with successive internal distances at most d, the bins
therefore nest strictly. If the node has r distinct positive dates,
a sequence of length q ≥ 1 satisfies K^(q−1) ≤ r. No simultaneous
bound on the distances between nonsuccessive members is needed.

## How to name a bin before its search

The encoder targets all residuals violating the condition. For each,
select one offending earlier label and one internal path of length
at most d to it. Send degrees in the union of the paths, a target
mask and a source mask. Use [all possible realisations](CROSSING_REPORT.md#one-message-for-a-whole-family-of-paths).
Every resulting component stays inside a single true block, even
when it joins several selected paths.

For each source send two bits saying where the common date s lies
relative to its bin [a,b]. The three possibilities give constraints

    b < s         gives   s ≥ b+1,
    s ≤ a         gives   s ≤ a,
    a < s ≤ b     gives   a+1 ≤ s ≤ b.

At the start of a target row, intersect the constraints from **already
processed** sources in its component, starting with the positive date
range. Write [p,q] for the result. It contains s and uses no future
replies. In particular a label can be a target now and a source later.

List the target bins cut by p or q, meaning that the integer in
question belongs to (l,h]. Let A be the set of distinct positive
trigger dates in [p,q]. It contains s. Also list a bin [l,h] as
heavy exactly when

    K · |A ∩ (l,h]| ≥ |A|.

Both counts use only dates in [p,q], and repeated dates count once.
Dates separating two bins contribute to the denominator even though
they cut neither. The cut ranges are disjoint, so the heavy bins
account for at most K entries. The two endpoint cuts give at most
K+2 entries in total, discarding duplicates.

Why must the true reply be listed? If neither endpoint cuts it,
p ≤ l < s ≤ h < q. For an earlier source with b < s this implies
b < l. For a source with s ≤ a it implies h < a. In the remaining
case a < l and h < b. Every date cutting the target lies in [p,q],
and [p,q] is contained in (a,b]. If the heavy test also fails, then

    K m(l,h) < number of distinct dates in [p,q] ≤ m(a,b).

This contradicts the choice of source. Thus a dc+2 bit index
suffices. Extra sources only narrow [p,q] and cannot spoil the
argument. The decoder forces the listed bin as a whole. The public
comparison tree can be replayed from that reply.

## Accounting and one application

Let P count targets and E path edges, so E ≤ dP. Use the same
likelihood account as [crossing reports](CROSSING_REPORT.md#cost)
with two sparse masks, one geometric degree per label, at most
2P source bits and (dc+2)P index bits. With all letters now
denoting expectations over the traversal,

    2^20 P ≤ 8n + J + (d+6)P + 2E,
    2^32 R ≤ 8n + J + 2D,    J ≤ 2(R+T),    2^24 T ≤ n.

Here D counts residuals, R unresolved final forecasts, J changed
basis bits and T exceptions and skips. The second line is the
unchanged retrospective account. In particular the final weighted
probes need no access to the causal message. If 2^16(R+T) > n,
these inequalities imply D > 2^14 n and 2^24 P < D.

For example, suppose that in each nonleaf node of size m the
closed outsiders can be covered by at most m/⌈log₂ m⌉² groups,
each within one block and of internal diameter at most d. Distances
may use vertices outside the group. The groups need not be known.
Each contributes at most 1+log_K m nontarget residuals, so the
total is O(Σ m/⌈log₂ m⌉) ≤ n by the geometric cutoff argument
of [FLOOD](../general/FLOOD.md#5-why-the-bad-sets-shrink), increasing the
absolute cutoff if necessary. This contradicts the failure bounds.
Consequently the O(n H log₂(2H)) comparison argument works under
this condition throughout prediction and repair, by the
[same minimax argument](WITNESS_CLOCK.md#4-why-excluding-a-fan-suffices).
The condition permits large distances between groups and makes
no claim about all minors of arbitrary matroids. The general
comparison bound is unchanged.

[Lean](../../LinearMatroid/NestedReports.lean) proves the endpoint,
heavy-list, chain and accounting inequalities. [Tests](../../scripts/check_nested_reports.py)
use exact posterior bins on finite distributions of permutations
and test the interval decoder with extra sources. Targeted cases
exercise the branches that random trials rarely reach.
For example, a source bin [0,6] followed by [2,4] with distinct
dates 1 through 6 gives a strict drop for K = 2. At K = 3 the
target is heavy by equality and neither endpoint lists it. Other
cases check repeated dates, clipping, both endpoint equalities
and a list attaining K+2. The degree reconstruction is tested
[separately](../../scripts/check_crossing_report.py). The distributional and
asymptotic arguments are written proofs.
