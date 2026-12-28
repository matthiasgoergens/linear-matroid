# Local problems shared by every possible optimum

[Paying only for outsiders](BLOCK_CREDIT.md) improves the residual
size to (1 + 5/D)u with O(Du) probes and optional size control.

Suppose we have an ordered sample in an arbitrary matroid. All labels
in block 1 are cheaper than all labels in block 2, and so on. We
know nothing about order *inside* a block. Break weight ties by ID.
The other u labels, called outsiders, can be anywhere among the n keys.

**Reduction.** For an integer b ≥ 1, use at most n comparisons to
find block maxima and at most 2b²u further comparisons. This can
enlarge the blocks with some outsiders. Before solving anything
inside the resulting blocks Cᵢ, we have:

* Two explicit matroid minors on each Cᵢ. For the unknown internal
  order, their minimum bases Eᵢ and Lᵢ satisfy

      Eᵢ ⊆ true winners in Cᵢ ⊆ Lᵢ.

* Public numbers dᵢ = rank(late minor) − rank(early minor), with

      Σ dᵢ ≤ 3n/b.

Thus the *sum* of the possible winner-count ranges over the blocks
is at most 3n/b, even if every single label is still unsettled.
Every union of blocks inherits the corresponding sum bound. No
comparisons inside blocks beyond finding initial maxima are needed
for this count guarantee.

Solve the two families locally. Contract the early winners, delete
the late losers. One ordinary minor remains on the still external
labels and exactly Σ dᵢ block labels. For prediction on the blocks
alone either family suffices, with at most Σ dᵢ mistakes. For
certification, if dᵢ = 0 solve only once. Otherwise one may solve
late first, then restrict the early minor to Lᵢ. It still contains
its optimum, and the second problem now has corank dᵢ.

The [pairwise approach](BLOCK_CONFLICTS.md) produces slices depending
on two hypothetical bases. Here **the same local problems work for
all completions** of the comparison transcript. We do enumerate
bases during preparation. Only weight comparisons are charged.

## What counts as a slot?

Keep the original maxima as fixed boundaries. Slot i ends at maximum
i inclusive. Give the final slot an implicit boundary +∞ and an
initially empty block. For each outsider x maintain an inclusive
interval [lo,hi] of possible slots, initially all slots. Comparing
to maximum i asks whether the slot exceeds i.

Freeze the current block contents C for a pass. After probing the
outsiders, consider two artificial greedy orders:

* Early puts each outsider immediately before the block in slot lo.
* Late puts each outsider immediately after the block in slot hi.

Keep true order within each block and use IDs within each outsider
group. These artificial orders need not realise the transcript.
For example, late can place x after a maximum known to exceed x.
What matters is that for every block label the early predecessor
set contains the actual one, which contains the late one. The rank
test for greedy gives the inclusions above.

Each local problem contracts the entire set of labels preceding
its block in the corresponding artificial order, then restricts to
the block. The ranks are differences of two ranks of known sets.
We can evaluate all dᵢ without solving any of these problems.

## The last partner test

For each basis B and outsider x outside B, forecast the last slot j
of a block member y in B with B−y+x a basis. Use zero if absent or
if x belongs to B. Call a forecast live when

    lo ≤ j ≤ hi  and  lo < hi.

Suppose f outsiders became pinned (lo = hi) in this pass. For B the
late basis, we claim

    Σ dᵢ ≤ f + number of live forecasts of B.

Indeed let T be the late block winners lost early. Contract B−T and
run early greedy again on the remaining labels. Each member of T
still loses by diminishing returns. The rank left is |T|, so |T|
distinct labels x outside B win. Each must precede some exchangeable
y in T in the early order. Otherwise its entire fundamental support
is contracted or already earlier. Late optimality puts y before x,
so x must be an outsider since the block order did not change.
Consequently

    lo(x) ≤ slot(y) ≤ j ≤ hi(x),

where the last inequality uses late optimality for *every* partner.
This charges each winner to a distinct pin or live forecast.

## Searching without the late basis

Use one record per basis, starting at weight one each pass. Process
each outsider once. Up to b times take a weighted median j of its
live forecasts, stopping if none remain. Test both boundaries j−1
and j, skipping already known or sentinel answers. Either x is
pinned to j, or the surviving forecasts are strictly on one side.
Hence at most 2⁻ᵇ of total weight remains live on this row. Add
2ᵇ times each such record's weight to itself for future rows.

Total weight at most doubles per outsider, starting at most 2ⁿ.
A record live on m rows ends with weight at least 2^(bm). Thus
bm ≤ n+u for every basis, even the late one determined afterwards.
This is the [weighted row argument](../prices/CHAIN_PROBE.md) with two
boundaries per vote.

If bf ≤ n, stop, leaving this pass's pins external. The charge
gives b Σ dᵢ ≤ 3n. Otherwise move all pins into their slots as
block members and restart with fresh weights, retaining the slot
intervals. Each restart absorbs more than n/b distinct outsiders.
There are at most b passes, including the last.

## Size control and the missing recurrence

One absorption can put nearly all outsiders in the same block.
**Skip its two local solves.** We still use the entire block as a
known set when constructing the later minors. Its internal order is
irrelevant there. We simply keep all its members in the residual
problem. This costs no further comparisons.

Specifically, if a block started with sᵢ labels and absorbed aᵢ,
skip it when aᵢ > b sᵢ. This always skips a populated sentinel
block. Each solved block now has size at most (b+1)sᵢ. At most u/b
original sample labels are skipped, since the arrivals are disjoint.
The residual minor thus has size at most

    u + u/b + 3n/b.

The terms pay for all original outsiders (including any skipped
arrivals), the skipped original sample labels and the gaps of the
solved blocks. One can choose the overload factor independently
of the probe depth b, replacing just the second denominator and
the local expansion factor accordingly.

This avoids a pitfall of splitting. A single median cut costs
linear comparisons, but restoring the initial block size after an
arbitrarily large influx by recursive median cuts can cost a
logarithmic factor.

Even without splitting, the two families together can have nearly
2n labels, and preparing many ordered blocks from scratch can cost
a sorting factor. Small total rank differences alone do not give
a contracting linear recurrence. The useful target is a cheap
preparation with inexpensive **late** problems and a way to exploit
the small coranks of the second problems.

## Checks

[Lean](../../LinearMatroid/BlockSandwich.lean) proves the width charge
from support and order hypotheses, the pass count, and the weighted
growth and final arithmetic given a small surviving mass per row.
The [predecessor lemma](../../LinearMatroid/ChainSandwich.lean) applies
unchanged. It also checks the skip charge and residual size arithmetic.
Constructing the trace and building the minors are written arguments.

Run `python3 -B scripts/check_block_sandwich.py` for enumerated bases of
small random binary matroids, including changes of internal order
and repeated absorption.
