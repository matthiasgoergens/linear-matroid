# Skip nested stretches in priced slot scheduling

Assign m compulsory jobs to distinct slots of minimum total price among
n numbered slots. Each job allows a nonempty half-open interval [a,b).
Prices are comparison keys, with ties broken by slot number. Reject
m > n immediately. We count all work on a word RAM with word indices.

Mark a job if its window crosses any other window, meaning
a < c < b < d in one of the two orientations. Let h be the longest
chain **among marked jobs** with both endpoints strictly nested at
each step. Take h = 0 if no job is marked.

**Theorem.** An optimal assignment or a report of infeasibility takes
deterministic O(m + (1+h)n) time and O(n+m) space. A second bound
below also accommodates a sparse core.

For example on 4k slots take k concentric windows [i,4k−i) for
0 ≤ i < k, and k windows [k+i,2k+i+1). The latter all cross each
other for k ≥ 2. There are quadratically many crossings, quadratic
total length and linear strict depth. Yet h = 1. We can solve the
crossing family with one chain of quotas and then use a single heap
program for all the enclosing windows.

## One round

Order jobs by increasing start, breaking ties by decreasing end, with
two stable bucket sorts. Retain this order throughout. For each round
on the surviving list **recompute marks among survivors** and do the
following. Each current mark is also an original mark, so the original
h remains an upper bound on marked depth.

1. Remove as **free** all windows that are contained in no remaining
   marked window. Containment includes equality. A running maximum end
   among marked windows, updated before testing, suffices.
2. From what remains remove the **outer** windows, those with no
   strictly surrounding window. Compare each end with the maximum end
   from strictly earlier start buckets.

Every survivor has a strict ancestor removed or present in step 2,
which in turn is contained in a marked window present at the start of
this round. Thus a survivor after t rounds has t strictly nested marked
ancestors by induction. At most h+1 rounds suffice.

To mark in linear time, scan the surviving sorted list with a stack.
Before pushing [a,b), pop expired ends ≤ a, then pop and mark every
remaining top with end < b. Ends decrease weakly from bottom to top.
Every marked window started strictly earlier by the tie rule. Conversely
a left participant still on the stack when its crossing partner arrives
must be popped then, since everything above it has an even smaller or
equal end. It cannot have expired earlier. Repeat in reflected coordinates
[n−b,n−a) to catch right participants.

## Restoring the rounds

Maintain only the cheapest occupied set. The alternating path argument
in [outer layers](SLOT_LAYERS.md#why-old-winners-stay) shows that every
old winning slot stays when we add jobs, provided the result is feasible.

Undo step 2 first, using the [two prefix bounds](SLOT_LAYERS.md#the-step-that-removes-the-interval-tests)
on the remaining slots. This is one linear quota solve. Its hypothesis
holds by the definition of outer, including for tied endpoints.

Undo step 1 in reverse sorted order. For the next free window J every
already restored job in this subproblem is contained in J or disjoint
from J. Indeed J crosses nothing. A proper container could not have
been sheltered by a marked window without sheltering J too, and a
free proper container comes later in restoration.

Consequently **every** old assignment has exactly the same load in J,
one for each old job contained there. If there is no free slot inside,
even rearrangement cannot help. Otherwise the cheapest free slot in J
is optimal. To see this, preservation gives an optimal extension by
one slot. That slot must lie in J by the fixed load, and any free slot
there works without moving old jobs.

Doing those minima literally could sort the prices. Instead build a
forest by opening windows in sorted order and closing them at their
ends, innermost first, before opening new ones at the same coordinate.
Insert each unused covered slot once into the innermost open heap.
On closing a window accept one cheapest item and meld the remainder
into its parent. Track sizes to detect failure. At the root discard
the remainder. The [offline heap solver](RAM.md) computes just the
accepted set in linear work. Disjoint subtrees commute, so their
traversal order does not matter. Only the set passes to the next round.

Store each removed job once. Maintain histograms of restored starts
and ends and a bitmap of used slots. Each round needs O(n+m) work
and reusable scratch space. As in [outer layers](SLOT_LAYERS.md),
one may stop after t rounds when the remaining sum V(t) of lengths
first satisfies V(t) ≤ (1+t)n, then run the cached sweep on that core.
The same stopping proof gives O(m + min_t ((1+t)n + V(t))) time.

## Recover the assignment in linear work for arbitrary windows

In increasing deadline order give each job the earliest remaining
chosen slot at or after its start. In any feasible completion, exchange
that slot with the job's assigned slot. The displaced owner can move
right since its deadline is no earlier. Bucket sorting suffices.

Here is a standalone delete-only successor implementation. Use blocks
of B = max(1, floor(log₂(n+1)/2)) bits, up to rounding, with a table
of first set bits built by halving even masks. The table costs O(√n).
If the suffix of the current block is empty, ask for the first nonempty
block starting at the next block. Maintain groups consisting of a run
of empty blocks and the following nonempty block, with a sentinel.
Begin with singleton groups. Whenever block i is empty initially or
becomes empty, unite its group with the group of i+1. A direct owner
array and the right endpoint of each group answer the query in O(1).

Rewrite owners in the smaller group at each union. Every rewrite at
least doubles the group size, so all rewrites together cost
O((1+n/B) log(2+n/B)) = O(n+1). This assignment step works regardless
of how the occupied set was found.

## Checks and limits

[Python](../../scripts/slot_cross.py) includes the bitmap assignment and both
reductions. The default oracles scan repeatedly for testing. To use
the linear heap algorithms, run the following after building
LinearMatroid.LinearRun. The text bridges use integer prices and add
process startup and I/O outside the in-memory bound.

    python3 -B scripts/check_slot_layers.py
    python3 -B - <<'PY'
    from slot_cross import schedule, lean_tree
    from slot_layers import lean_choose
    print(schedule([9,1,4,7,2,5,0,3], [(0,8),(1,7),(1,4),(2,5),(2,3)],
                   lean_choose, lean_tree, hybrid=False))
    PY

[Lean](../../LinearMatroid/SlotLayers.lean) checks exposure, the fixed-load
identity, the marked ancestor induction, and the earlier cut and stopping
lemmas. Stack detection, preservation, assembly of the heap programs,
assignment and their cost analysis remain paper arguments.

Recomputing marks can beat the static h bound. Take [i,3k−i) for
0 ≤ i < k and a single [k,4k) crossing every one. All k nested jobs
are initially marked. The first outer layer removes the lone crossing
partner, so the entire remainder is free in round two.

The algorithm can still take quadratic work. Take two chains
[i,4k−i) and [k+i,5k−i) for 0 ≤ i < k. Every pair from opposite
chains crosses, and each round removes just the two outermost jobs
until the sparse stopping rule applies. [Relaxing one side at a time](SLOT_PAIR.md)
solves this family in linear total time. Linear total time for unrestricted windows stays open here.
