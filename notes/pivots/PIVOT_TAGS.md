# Random pivots can split components independently

This answers the question in section 38 of Claude's handoff. The
[original random pivot proof](LAZY_PIVOTS.md) counts disjoint spans,
which can overlap after taking components. The [checkpoint argument](CHECKPOINT.md)
works with those overlaps and extends to uniform random pivots.

Discard loops and contract coloops, separate components freely and
choose a uniform pivot in each active component. Partition at the
pivot, decide it by its rank increment and recurse on the two slices.
At each depth we count one visit per active label. For each label x
other than an original loop or coloop put any probability measure on
the gaps of the original order, **common to all labels**. Write p(x)
for the mass between x and its original threshold partner. Then

    E comparisons = O(n + ∑ log₂(1/p(x))).

Uniform mass on the n−1 gaps gives the rank distance bound. One can
also use different measures inside different starting components.
The algorithm sees neither the measures nor the partners.

Fix a gap. A straddling m-label component with pivot of zero-based
rank i can have children straddling this gap on at most one side.
Their combined size is at most max(i,m−i−1), since exploding into
components just partitions the side. Averaging gives at most 3m/4.
No descendants of a nonstraddling component can start straddling.
Hence expected straddling population at depth j is at most n(3/4)^j.

Every active label retains its original partner by the
[projection argument](CHECKPOINT.md#algorithm-and-projection).
Integrating over the gaps gives E ∑ p(x) ≤ n(3/4)^j on the active
labels at depth j. Those with p(x) ≥ (3/4)^(j/2) have expected
population at most n(3/4)^(j/2), summable. Each remaining label can
be counted at most 1 + 2 log₍₄/₃₎(1/p(x)) times.

Alternatively tag each label with a single separating gap. If f labels
share a tag, their expected total number of visits is bounded by the
sum over j of min(f,n(3/4)^j). At cutoff ⌈log₍₄/₃₎(n/f)⌉ the geometric
tail including the cutoff is at most 4f. For tag entropy H this gives
at most 5n + nH/log₂(4/3) visits, using n active labels initially.
The algorithm does not need to know which tags could be shared.

[Lean](../../LinearMatroid/PivotTags.lean) proves the one-pivot bound
and the geometric tail given conditional contraction in integer units.
