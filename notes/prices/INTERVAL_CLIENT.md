# Revisiting a threshold costs no new setup

The [stopped path simulator](../channels/STOPPED_PATHS.md) lets a label stop at
any node of a fixed search tree. The [trigger sweep](TRIGGER_SWEEP.md)
allows adaptive thresholds but retires a label at the first yes.
Here we can change direction, resume a stopped search, and interleave
arbitrarily many sweeps. The bound is deterministic on each input.

## Statement

Each row y has an unknown integer slot x in [0,n_y]. A test x < t
costs one comparison. For example, x counts the cheaper anchors in
a known sorted chain. Different rows can use different chains.
Fix a finite deterministic client requesting these tests, interleaved
with C ordinary comparisons. Condition on any public coins.

Give a finite menu of boxes with positive weights of sum W. A box
has one interval [L,U] per row. It works on an input if it contains
the slots and each requested test on the actual run is constant on
its row interval. No condition on ordinary comparisons is needed.
Let w be the **sum** of weights of all boxes working on this input.
Let d count distinct (row, answer) pairs in the requested tests.

There is an exact simulator using at most

    C + (d + log₂(W/w)) / log₂(3/2)

comparisons whenever w > 0. The simulator knows the menu but is
never told which boxes work. It can fall back to direct testing
if the menu runs out. All structural work is free.

## One probe

Cache a physical interval for each row, initially the full range.
Return every implied reply for free. At an unresolved request x < t
discard boxes straddling the cut, since they cannot work. Also discard
boxes disjoint from the cache on any row. Write M for remaining mass.

Orient the row so at least half the mass says x ≥ t. To reverse
replace x by n_y − x, t by n_y + 1 − t, and [L,U] by
[n_y − U,n_y − L]. Pick the largest s ≥ t with

    mass(L ≥ s) ≥ M/3.

It exists since the supporting side has at least half. Also s is
within the cache since some surviving interval reaches it. Probe
x ≥ s, tighten the cache and discard disjoint boxes.

* On a miss all boxes with L ≥ s disappear. Retry the original
  request if it is still unresolved.
* On a hit all opponents disappear. Halve the weight of every
  survivor with L ≤ s. Only the strict tail L > s can keep full
  weight. It had mass less than M/3, so at most 2M/3 remains.

A halved box had t ≤ L ≤ s. Every future request in this direction
that it could support is now cached. Thus a working box pays at most
d halvings, even when other rows determine the next request. After
p probes we have

    w / 2^d ≤ remaining mass ≤ W (2/3)^p.

This proves the claim. Even with no working box, each probe strictly
shrinks a finite cache. Ordinary comparisons are passed through
directly. Extra probes stay private to the simulator.

## What to encode

Take the terminal box, intersecting just the **requested** tests
on each row. Its endpoints are the largest negative threshold and
one less than the smallest positive threshold, with the original
limits as defaults. Any slot vector inside reproduces the same run
when given the same ordinary replies, by induction on the client.
With no ordinary queries the box and transcript determine each other.
So we cannot hide transcript entropy merely by erasing intermediate
answers.

Weight boxes by their probabilities under any joint prior. With m
rows the expected bound is

    E C + (2m + H(terminal box)) / log₂(3/2).

Alternatively give a box of code length b weight 2^(-b) for a
prefix code. This gives a per-input bound without minimax.

## Application to repeated matroid sweeps

At one [prediction node](../general/FLOOD.md#2-one-forecast-per-label) keep
the same sorted anchors. Run the [trigger sweep](TRIGGER_SWEEP.md)
but allow a public rule to restart retired rows, including at earlier
steps. Here is one safe budget for such experiments. Allow at most
R ≥ 2 sweeps, restarting only rows retired by a batch whose **old**
outcome (slot < t−1) had conditional probability ≥ 1−1/R².
Keep the same eligibility threshold δ and condition throughout on
the virtual history, including all previous sweeps.

The entire experiment costs O(m(1 + log₂(1/δ))) expected comparisons,
uniformly in R. Indeed, at ordinary batches the three-way entropy
is at most (log₂(1/δ)+3) times retirement probability, and each row
retires at most once at such a batch. At restart-eligible batches
entropy is at most H₂(1/R²)+1/R². Each has retirement probability
at least 3/4, so their expected number is at most 4mR/3. Their total
entropy is O(m log(R)/R). The chain rule and the simulator finish
the proof. This also permits partial sweeps and adaptive early exits.

This buys retries for the most predictable jumps. It gives no
guarantee that those retries locate the hidden admissions, and
jumps only to √δ need not qualify. The general comparison bound
in [FLOOD](../general/FLOOD.md) is unchanged.

## Checks

[Lean](../../LinearMatroid/IntervalClient.lean) proves replay for pure
threshold clients, weighted pivot existence, the two contraction
inequalities, directional settlement and the iterated budget.
It also contains arithmetic lemmas for a two-quantile entropy
argument superseded by the one-probe proof. The menu updates,
entropy and matroid application above remain written proofs.
[Finite tests](../../scripts/check_interval_client.py) check arbitrary interleaved
thresholds, weighted menus, retries and the potential at every probe.
