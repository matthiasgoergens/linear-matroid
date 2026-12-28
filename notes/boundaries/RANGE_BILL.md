# Charge a local solve where uncertainty disappears

[Sorted set maxima](ORDERED_MAXIMA.md) replace triangular width by
induced matching size in the expected bound.

Given a comparison transcript P, fix any rooted binary tree on the
labels. Write R(A) for the [range of the winner count](CHAIN_RANGE.md)
in a subtree A over all extensions of P. At each internal node v put

    sᵥ = R(left) + R(right),      dᵥ = sᵥ − R(parent).

Here parent means the union at v. Each dᵥ is nonnegative by addition
of the two counts. They sum to the number of unsettled labels, at most
n, because the root range is zero.

Across each tree edge assume directional [triangular width](../ideals/IDEAL_BLOCKS.md)
at most b in P. That is, any list of known comparisons xᵢ < yᵢ going
in one direction across the cut, with xⱼ < yᵢ absent for every j > i,
has length at most b. Include all transitive consequences.

**Theorem.** If C(m) ≥ 1 is a nondecreasing comparison rate per
label for arbitrary matroids on at most m labels, the additional
cost of exact optimisation on this transcript is

    O(n log₂(2+b) + Σᵥ dᵥ C(4sᵥ)).                              (1)

Skip zero coefficients. The statement holds deterministically or
in worst-input expectation with fresh Las Vegas calls. As usual all
unweighted work, including choosing the tree, is free. Use strict
prices with public tie breaking.

In particular, for the [laminar repair tree](../heaps/LAMINAR_MERGE.md)
b ≤ 1. At an internal cut all known comparisons crossing it go
from the inside H labels to one set of outside rejections, forming
a rectangle. Leaf cuts also have width at most one in each direction.
Use only the precedences implied by the relaxed answer. All ranges
are available by rank formulas or enumeration. With relaxed nullity
k every sᵥ ≤ 2 max(1,k), so including preparation this gives

    O(n C(8 max(1,k))).

For example [the general solver](../general/FLOOD.md) gives expected rate
C(m) = O(H log₂²(2H)), H = 1 + log* m. More importantly, (1) only
charges that rate on the range lost at the corresponding scale.
On a long chain carrying a large constant range, each merge pays
only for the range arriving from its side branch.

There is also a deterministic bound for **arbitrary P**, independent
of b, of O(n + Σᵥ dᵥ log₂(2+sᵥ)). Simply sort each called block
and compute both conditional answers for free. Apply the same
accounting below with rate log₂(2+m) and no context discovery.

## Delay the calls

Retire the fixed leaves. Work upwards, keeping unsorted sets of live
labels. At a node A with m incoming live labels do the following.

* If m ≤ 2R(A), pass them on without comparing anything.
* Otherwise run the two conditional tests below, comparing only
  within those m labels. At most R(A) survive.

The root finishes the computation. Each call retires at least half
its input, so the sum of the m's over calls is at most 2n. This
already explains the first term of (1). It also lets us use the
actual local width bᵥ of the initial cut in an alternative first
term Σ_calls m log₂(2+bᵥ). At the root use width zero.

## Why a call works

Retain the full comparison closure. Retired winners are contracted,
retired losers deleted. Every extension of the induced order on live
labels lifts to a full extension by imposing that order and sorting
topologically. The greedy answer there restricts to the minor answer
because the fixings are certified for every such extension. In
particular the live count range on A is at most its original R(A).
At this cut all comparisons made so far are internal to its two
shores. Its triangular width cannot increase. In each diagonal
comparison path take the first original edge crossing in that
direction. A forbidden comparison between the new witnesses would
concatenate with the paths to violate the original list condition.

Freeze this live transcript for the call. Imagine the true order on
the m inside labels. The [early and late orders](../packets/VIRTUAL_RANGE.md)
give the least and greatest winning sets inside, under inclusion,
conditional on that order. Put each exterior label as soon as all
its inside predecessors have appeared, or as late as possible before
its first inside successor. Resolve slot ties by a fixed extension.
These are legal since predecessor sets grow along exterior relations,
and dually for successors. In the early order every possible exterior
predecessor of each inside label precedes it simultaneously. The late
order has the opposite property. Diminishing returns proves the claim.
Their two counts differ by at most R(A) **in total**, regardless of
how many segments we use to compute the answers.

Use [context changes](../ideals/IDEAL_BLOCKS.md#one-round) to implement the
tests. Before inside position i, the late exterior prefix is the
union of exterior predecessors through i. The early exterior prefix
is the exterior minus the union of exterior successors from i onward.
Each union changes at most b times, since each new witness gives a
triangular list in the corresponding scan direction. Locate changes
by recursively bisecting by median only pieces with different endpoint
unions. Endpoint unions require just the sets of labels, and the
order of halves is certified by selection. At depth j there are at
most min(2^j,2b) splits of size at most ⌈m/2^j⌉. Including the
initial check this costs O(m log₂(2+b)) comparisons.

On each consecutive segment where both exterior prefixes are constant,
run two ordinary optimisations. Contract the earlier inside segments
and the respective exterior prefix, then restrict to this segment.
These are exactly the two conditional scans by the greedy rank test.
Their total cost is O(m C(m)). Retire agreements. The conclusions
are certified by the comparisons even when the internal order was
never learned, since every compatible internal order gives the
same segment sets, contexts and returned local answers. Keep all
actual comparisons and none of the imagined exterior placements.

## The accounting lemma

For every integer t ≥ 1, on every execution,

    Σ_{calls with m ≥ 4t} m  ≤  8 Σ_{v with sᵥ ≥ t} dᵥ.          (2)

Here is a proof that also works with extra retirements. Give a
subtree with range r and output size l ≤ 2r the potential

    φ(r,l) = max(0, 8r − 2l − 8t).

Leaves have zero potential. At a merge with incoming size m and
incoming range s, the child potentials sum to at most
max(0,8s−2m−8t), since both untruncated terms before subtracting
8t are nonnegative. If s < t this vanishes and m ≤ 2s is small.
Otherwise the parent potential plus 8(s−r) is at least 8s−2l−8t
and nonnegative. This covers the child potentials since l ≤ m.
For a charged call, m ≥ 4t and 2l ≤ m. The same expression covers
an extra m even if the child potentials vanish, as 2s ≥ m.
Telescope and use zero root potential.

To sum (2), charge each call first at rate C(4), then add
C(4(t+1))−C(4t) whenever m ≥ 4t. This covers C(m). The base
volume is at most twice the unsettled leaf count. The increments
charge at most 8dᵥ C(4(sᵥ+1)) per node including the base.
To remove the index shift, observe that an ordinary solve on up to 8s
labels costs O(C(4s)) per label by one median split, solving the
cheaper half by restriction and the dearer after contracting it.
Formally use the nondecreasing rate C(⌈m/2⌉) throughout the first
summation. For s ≥ 1, 2(s+1) ≤ 4s. This proves (1) without a
regularity assumption on the supplied rate. For expected costs
condition before each call, then use the pathwise bound.

## Example and scope

Even with no comparisons the profile can improve on a maximum.
Take private parallel pairs and one arbitrary loopless m-label
summand of positive rank, then truncate the direct sum by one.
Use at least two private pairs. The matroid is connected since
every old basis is now a circuit and nonparallel pairs extend to
an old basis. Group each pair, group the summand, then join these
blocks by a binary tree. With empty P ranges are ordinary connectivity.
All unions of whole blocks have range at most one. Inside the arbitrary
summand the d's sum to at most m by telescoping. Hence the cost is
O(n + m C(4m)), linear for m C(4m) = O(n).

For an even m and a uniform half-rank summand every tree has a cut
splitting its labels with both parts at least m/3, by descending
towards the larger child until its count first falls below 2m/3.
The cut has connectivity at least m/3−1 even after truncation.
This illustrates the difference in bounds, without claiming that
the uniform summand itself is hard.

The result does not guarantee a cheap initial transcript. For example
on a uniform half-rank matroid without comparisons all ranges at cuts
of size at most n/2 equal the smaller shore size. One can instead
solve that instance immediately by selection.

[Lean](../../LinearMatroid/RangeBill.lean) verifies (2) for abstract runs.
[Tests](../../scripts/check_range_bill.py) maximise its violation by dynamic
programming through 32 leaves and stress balanced and comb trees.
The reduction to those runs and the weighted sum are written proofs.
