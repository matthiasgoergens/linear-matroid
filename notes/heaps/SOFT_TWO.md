# One-ended soft heaps for a shy double-ended meldable heap

The input is an offline tree of insertions, destructive melds and pops at
either end. Return three sets of labels, those popped as minima, those
still present and those popped as maxima. Break weight ties consistently
by label. We can use **one static soft min-heap per batch of arrivals**.
The soft heaps never have to meld or support max operations.

The [Lean solver](../../LinearMatroid/SoftSolve.lean) also gives a maximum-weight
set of prescribed feasible size under laminar lower and upper quotas.
The [earlier algorithm](TWO_SIDED.md) has a smaller comparison bound.
The point of this version is to see how little information about each
batch suffices.

## What a drain tells us

Insert all m labels and perform m extractions. Write e = floor(m/64).
An extraction reports a set, possibly empty. After i extractions the union
must contain the true i smallest labels and have size at most i + e.
Keep only first reports and flatten them, breaking ties within each report
arbitrarily. The result is a permutation.

A raised-key soft heap can report each label on its first corruption or
its clean extraction, whichever comes first. A still unreported label is
clean and resident. Every earlier extracted effective minimum was at most
its weight, so at least i labels are truly cheaper than it. The extra
reports are precisely the reported labels still resident, all corrupt.
Only the **simultaneous** corruption bound matters. See
[CorruptDrain.drain](../../LinearMatroid/SoftCorruption.lean) and
[Drain.covers](../../LinearMatroid/SoftOrder.lean).

## Why groups of four work

Take consecutive groups of four in the flattened stream, allowing a short
last group. Compare original keys to find each group's minimum.
For any threshold let q count arrivals at or below it, and p count such
group minima. Then

    q ≤ 4p ≤ q + e + 3.

Each cheap arrival belongs to a group with a cheap minimum. Conversely,
after q extractions every cheap arrival has appeared, in at most q + e
positions. Every group with a cheap minimum therefore meets that prefix.
Rounding its length up to a multiple of four costs at most three.
This [lemma](../../LinearMatroid/SoftBlock.lean) works even if a batch reports
some of its largest items first.

## From representatives to certified rejections

First solve a closed tree, where every label is eventually popped.
Reverse the order and swap successful pop counts if needed so at least
half are minimum pops, called rejections. Undo this reversal on return.
For n ≤ 1944 use direct comparisons. Otherwise, if there are more than
n/108 batches, apply the [path reduction](TWOPATH.md) with block size
1944. It preserves the answer and gives at most n/108 batches. This step
can still do exact local sorting. Already sparse trees go straight to
the soft heaps with unsorted arrivals.

1. Sample each arrival batch by the group minima above. Meld the sampled
   child outputs with these representatives. At a node with K successful
   minimum pops and N final residents, pop floor(K/4) sample minima and
   enough sample maxima to leave ceil(N/4) residents.
2. Solve this smaller closed tree recursively. In each arrival batch
   find the largest representative y eventually rejected in the sample.
   If one exists, scan the original batch and mark every label at most y.
3. Remove all marks using the [rejection reduction](../../LinearMatroid/TwoDelete.lean),
   solve the residual tree recursively and restore the marks as rejections.

**Why scan?** A group can contain a very large early report. Rejecting
its minimum does not justify rejecting the other three. Instead the
[threshold proof](../../LinearMatroid/TwoSampleLift.lean) transports q ≤ 4p
through melds and pops. While y survives a node in the sample, fewer
than ceil(N/4) cheaper sample items remain after its minimum pops.
Hence fewer than N cheaper full items remain after the full minimum
pops, so no full item at or below y can be taken as a maximum. At the
node rejecting y, applying the inequality through y puts all remaining
full items at or below y among the K minimum pops. This certifies the
scan, even without knowing when y was rejected.

If r representatives from that batch were rejected, at least r are at
or below y. The other half of the group inequality gives at least
4r − e − 3 marks. This is a guarantee on the whole batch.
See [the scan](../../LinearMatroid/SoftMark.lean) and
[the sampling pass](../../LinearMatroid/SoftPlan.lean).

## Paying for both recursive calls

Let h count batches, s sample labels, d full rejections, r sample
rejections and z marks, now summed over the tree. Rounding and the scan give

    4s ≤ n + 3h,    d ≤ 4r + 3h,    4r ≤ z + 3h + floor(n/64).

Using d ≥ n/2 and h ≤ n/108 gives

    s + (n − z) ≤ 3n/4 + 27h/4 + floor(n/64) ≤ 7n/8.

Lean also allows the looser accounting that charges floor(n/64) extra
batches for grouping and marking. The same 7n/8 bound holds.
For drains costing at most Cm comparisons per batch of m labels, the
nonrecursive budget is (1944 + C + 4 + 2)n for compression, draining,
grouping and scanning. Summing gives **8(C + 1950)n** for closed trees.
For arbitrary trees, finish once with all minimum pops and once with
all maximum pops. The first completion identifies the original maximum
pops, the second identifies the original minimum pops, and the remaining
labels are survivors. This doubles the bound.

## A concrete static soft heap

[SoftRaised](../../LinearMatroid/SoftRaised.lean) selects the smallest e + 1
remaining labels, or all remaining labels if fewer. Raise them to their
block maximum, extract that maximum first and report the whole block.
The other at most e tied residents leave silently before the next block.
There are at most 64 selections, each with a linear comparison bound.
This implements just the insert-all, drain-all interface.

In namespace `LinearMatroid.SoftOrder`, `heap` and `quotas` take a drain
oracle. The unconditional theorems `raised_heap` and `raised_quotas`
instantiate it with C = 4,194,305, giving 67,140,080n and 33,570,040n
comparisons respectively. These are conservative decision-tree bounds.
They say nothing about machine time or an online heap.

Run `python3 -B scripts/check_soft_two.py` for [prototype](../../scripts/soft_two.py) tests
including adversarial first reports. Lean proves the mathematical
algorithm independently of the Python implementation.

## Relation to near-sorting

Chazelle's [soft heap paper, §2, applications 4 and 5](https://www.cs.cmu.edu/afs/cs/academic/class/15859-f05/www/documents/p1012-chazelle.pdf#page=3)
bounds the total inversions of a drain in deletion order. Theorem 2.1
gives a separate construction bounding absolute rank displacement.

For first reports we can bound inversions **per arriving label**.
[Drain.near](../../LinearMatroid/NearSort.lean) proves that at most e strictly
larger labels precede each x. If q labels are at most x, all q occur in
the first q + e positions, which leaves room for only e larger labels.
Thus total inversions are at most en. A label can still be very early.
With e = 1 one may report the largest label alongside the first minimum,
flatten it first, report each remaining minimum in turn and end with an
empty report. The largest label moves n−1 positions. This distinction
is why the certification scan checks original keys.

[Greedy after a global drain](DRAIN_GREEDY.md) gives an all-matroid
deficit bound, exact batch certificates and a slot-based interpretation
of the nested algorithm.
