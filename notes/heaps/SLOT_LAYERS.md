# Priced slots by peeling outer windows

[Skipping nested stretches](SLOT_CROSS.md) gives linear total time when
strict containment depth is bounded among jobs involved in crossings.

Given n slots with arbitrary comparable prices, assign m compulsory unit
jobs to distinct slots in their half-open windows [l,r) at minimum total
price. Charge for the assignment and **all** the bookkeeping. Reject
m > n immediately. Assume integer endpoints from 0 through n.

Peel all windows that no other remaining window strictly surrounds.
Strict means **both** endpoints are strictly outside. Repeat. Let h
be the number of rounds, equivalently the maximum strict chain length,
and V(t) the sum of lengths of windows left after t rounds.

**Theorem.** Deterministic total work, including price comparisons, is

    O(m + min_{0 ≤ t ≤ h} ((1+t)n + V(t))).

In particular bounded strict depth gives linear time, even with quadratic
total window length. So does bounded depth just among windows longer
than a fixed threshold. More generally the short part only needs linear
total length. One can have unbounded depth and quadratic total length
simultaneously. Take floor(√n) concentric short windows of lengths
1,3,5,... and floor(n/2) full windows. One peel suffices.

## Why old winners stay

Break ties by slot ID. Adding one feasible job preserves every old
greedy winning slot. For a proof let F be the cheapest occupied set
before the addition and G the cheapest after. Overlay assignments
realising F and G, using two colours. The alternating path starting
at the new job ends at an extra G slot. If a slot in F is missing
from G, its path must end at another extra G slot. Swapping colours
on this second path is legal in both assignments, and improves one
of them under strict priorities, a contradiction. Here compare sets
lexicographically at their cheapest difference. This computes minimum
total price by matroid greedy on the transversal matroid of slots.
Apply the argument one job at a time. Only the occupied slots stay
fixed. The jobs using them can change.

## The step that removes the interval tests

Start from any feasible old assignment with occupied set F. Add a
batch such that **no processed window, old or new, strictly surrounds
a new window**. For a set T containing F with one slot per processed
job, test just the following at every cut c, counting all processed jobs.

    # deadlines ≤ c  ≤  # T slots < c  ≤  # releases < c.

Necessity is immediate. For sufficiency consider any [a,b). If it
contains no complete new window, F already supplies enough slots for
the jobs contained there. Otherwise no processed job can start before
a AND finish after b. The number of jobs completely inside is exactly

    # jobs − # releases < a − # deadlines > b.

The cuts at a and b give at least this many slots inside. This proves
all interval Hall tests. They imply Hall for every subfamily by
splitting the union of its windows into disjoint interval components.

Thus, subtracting the prefix counts of F, we get lower and upper
quotas on prefixes of the unused slots. These form just one chain.
Use the [linear quota solver](RAM.md) with cheaper slots preferred.
Infeasible prefix bounds mean the enlarged instance is infeasible by
preservation. Keep the new occupied set and forget the assignment.

For example add [0,3) and [1,4) to [1,3) on four slots. The old job
forces a middle slot. The two new jobs may use the two ends. If
we processed the middle job last, the old windows would still be
legal here because each shares an endpoint with it. In contrast,
adding [1,2) to [0,3) on three slots can fool the cut tests. Slots
0 and 2 pass every cut but cannot serve the inner job.

## Choosing the stopping depth and producing the schedule

Bucket by release. Sweep left to right maintaining the maximum deadline
of jobs in strictly earlier buckets. Peel a job if its deadline is at
least this maximum. Update the maximum only after testing the bucket.
Each pass takes O(n+m) time. Stop at the first d with V(d) ≤ (d+1)n.
For t ≥ d the cost expression at d is at most twice that at t.
For t < d, V(t) ≥ V(d−1) > dn, giving the same guarantee.

Run the [cached sweep](../trees/RANGE_RELEASE.md#a-linear-sweep-in-the-number-of-eligible-pairs)
on the remaining jobs in O(n+V(d)) time. Restore peeled layers in
reverse, one chain each. Maintain histograms of all processed releases
and deadlines. A scan of these and a bitmap of occupied slots supplies
each chain in O(n) time. Space is O(n+m) with arrays reused.

Finally bucket all jobs by deadline, breaking ties by increasing
release using two stable bucket passes. Give each its earliest free
chosen slot in its window. In a feasible completion its previous slot
can go to the displaced owner, whose deadline is no earlier. Scan
each core job's window directly. Within each peeled layer releases
are nondecreasing in this order, since a decrease across distinct
deadlines would give strict containment. Hence keep one forward cursor
per layer. All positions skipped are either unavailable or forever
too early for that layer. The assignment fits the same bound.

## Implementation and proof boundary

[Python](../../scripts/slot_layers.py) implements both the hybrid and pure peeling.
Its default quota oracle uses repeated scans for independent testing.
For the linear algorithm use the [Lean backend](../../SlotBackend.lean),
which converts each cut to forced acceptances and rejections, calling
Ram.Fast.solve. The work bound is for an in-memory implementation
with word indices and constant-time price comparisons. The demonstration
bridge uses integer prices and pays extra text I/O and Lean startup.

    lake build LinearMatroid.LinearRun
    python3 -B scripts/check_slot_layers.py
    python3 -B - <<'PY'
    from slot_layers import schedule, lean_choose
    print(schedule([-2,1,5,4,3,0,6,0],
                   [(0,8),(0,7),(1,6),(2,5),(1,5),(3,8)], lean_choose))
    PY

[Lean](../../LinearMatroid/SlotLayers.lean) proves the interval count identity,
the reduction to the two cuts given the old tests and preserved counts,
and the adaptive stopping estimate. The alternating paths, Hall theorem
application, layer construction, assignment and program correspondence
are paper arguments. The bound can still be superlinear for arbitrary
depth. The [comparison-only algorithm](../trees/RANGE_RELEASE.md) has a different
guarantee on unrestricted windows.
