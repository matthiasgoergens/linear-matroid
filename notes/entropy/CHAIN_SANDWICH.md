# Certifying almost all of a sorted subset

[One bit per competitor](../exchanges/CHAIN_LOSERS.md) reduces 3u/b to 2m/b for m actual competitors, using only possible exchanges as probes.

[Localising the chain](../exchanges/CHAIN_BRIDGES.md) replaces the number of outsiders by the number of bridges between possible competitors.

[Block certificates](../boundaries/BLOCK_SANDWICH.md) give two explicit minors
per unordered block with small total rank difference, shared by
every completion of the transcript.

Let C be a known sorted subset of an arbitrary matroid. There are
u other labels U whose positions are unknown. We want the minimum
basis in a strict order, breaking ties by public ID.

**Theorem.** For every integer b ≥ 1, at most bu deterministic
comparisons certify the exact membership of every label of C except
for a **known set of at most ⌊3u/b⌋ labels**. All comparisons are
between U and C. The algorithm returns one ordinary minor on U and
the exceptions. Solving it and adding the certified winners gives
the exact answer. Even an enormous C costs nothing extra in this
comparison model. The construction can enumerate exponentially many
bases.

For instance, with 12 comparisons per unsorted label the remaining
problem has at most 1.25u elements. In contrast to a prediction with
few errors, every membership we announce is irrevocable. No repair
is needed here.

## Early and late

First scan C with U absent, then with all of U contracted. A chain
label that wins in the second scan always wins, and one that loses
in the first always loses. Its true cheaper prefix lies between the
two prefixes in the rank test. The number of differences is exactly

    r(C) + r(U) − r(E) ≤ u.

Contract the certain winners and delete the certain losers. Keep
calling the remaining chain C. There are now at most 2u labels.
In fact the following argument with chain length c uses (2u+c)/b
as its exception bound.

A probe compares an outsider x in U with the j-th member of C.
Number positions from one. For each outsider keep the interval
[lo(x),hi(x)] of possible slots, where a slot counts cheaper members
of C. We never compare outsiders to each other.

Complete the input in two ways. Put every outsider in its earliest
allowed slot, then put every outsider in its latest allowed slot.
Break ties within slots arbitrarily. Both are possible orders.
Compute both optima by free greedy scans. For every chain label the
set of cheaper labels in the early completion contains its real
predecessors, which in turn contain its predecessors in the late
completion. Thus the chain winners satisfy

    early ⊆ actual ⊆ late.

In particular **the differences are exactly the ambiguous chain
labels**. Unlike a bound on pairwise Hamming distance, this controls
the union of all possible changes at once.

## What should the probes learn?

Imagine we knew B, the basis of the late completion. For each x in
U outside B, forecast the position of the **last** chain member y
for which B − y + x is a basis. Use zero if none exists or x belongs
to B. Late optimality implies this position is at most hi(x). Call a
forecast unresolved if it exceeds lo(x) and is at most hi(x).

Let S be the chain labels winning late and losing early. Contract
B − S. Every member of S still loses in the early order since
contractions only strengthen its predecessor test. The remaining
rank is |S|, so |S| distinct labels outside B win. Each such x
precedes some exchangeable y in S in the early order. Otherwise all
members of its fundamental support at B would be contracted or
already cheaper and x would lose. But y precedes x in the late order.
Thus x must be in U, and

    lo(x) < position(y) ≤ forecast(x) ≤ hi(x).

This proves |S| is bounded by the number of unresolved forecasts
for the late basis. We need only the last partner of an outsider,
even though we certify both winners and losers. No exchange matching
or knowledge of the actual optimum is required.

## The late basis depends on the probes

Use the [weighted row search](../prices/CHAIN_PROBE.md#the-row-lemma) with
one record per basis, initially of weight one. For each x, probe a
weighted median of the still unresolved positive forecasts, keeping
only positions still unresolved after the reply. Repeat at most b
times. The surviving weight is at most a 2⁻ᵇ fraction of the total.
Add 2ᵇ times its current weight to each surviving record's weight
and retain all records for the next outsider.

Total weight at most doubles per outsider, starting at most 2^(u+c).
A record unresolved on d outsiders has final weight at least 2^(bd).
Consequently bd ≤ 2u+c for **every** basis, including the one we
choose after finishing the probes. This proves the theorem.

## Consequence for random projections

Use the [local projection reduction](../projections/LOCAL_RELEASE.md). Its training
answer is sorted once. In each small test minor the retained training
winners form a known chain. The other u_T labels are local nominees,
so u_T ≤ |T − S|, where S here denotes the training sample.
With b = 3D for any positive integer D, all the ordinary solves
together have deterministic total size at most

    (1 + 1/D) ∑ u_T ≤ (1 + 1/D)(q − |S|).

The extra probes number at most 3Dq. The shared repair of misses
outside the candidate sets is still needed. For fixed D the complete
overhead stays expected linear. At half rank and D = 2 the ordinary
solves use at most 3n/4 elements in total. They return the separate
random projections. Their union can still be small, even on a uniform
matroid, so this is not a recurrence for the full optimum.

## Verification

[SortedMinor.lean](../../LinearMatroid/SortedMinor.lean) proves the initial
trimming bound and also contains the earlier, weaker prediction and
square-repair accounting. [ChainSandwich.lean](../../LinearMatroid/ChainSandwich.lean)
proves the predecessor sandwich, the uncertainty bound via the
rank-based Hall lemma, and the size calculation using the probe
trace. The fundamental-support and slot assumptions, construction
of the trace from the algorithm and assembly of the minor are
mathematical arguments here. The [Python prototype](../../scripts/sorted_minor.py)
uses only the one-call version. In [the batch code](../../scripts/local_release.py)
pass `shrink=(before, D)` where `before(x,y)` tests x cheaper than y.

    python3 -B scripts/check_sorted_minor.py
    python3 -B scripts/check_local_batch.py
