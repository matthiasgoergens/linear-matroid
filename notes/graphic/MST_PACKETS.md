# Quadratic scans suffice for the MST frontier

This is a third implementation of the [local search](MST_RUNS.md).
It uses unsorted arrays, linked lists, a counter and cached minima.
It never needs online corruption reports. It **does** use one-sided
approximation. For a version with no approximate queue at execution
time, compile this strategy into the [finite exploration game](MST_RUNS.md#eliminating-even-the-run-structure-at-execution-time).

Why can we afford to be sloppy? The exploration edges are disposable.
We recompute the exact local forest. The only mistakes that can hurt
us are on edges still crossing the boundary when we contract the piece.
Save those edges separately for the final recursive call.

## Algorithm

In [scripts/packet_frontier.py](../../scripts/packet_frontier.py), each packet is a linked
list of live edges with its **actual maximum last**. Use edge IDs
to break ties. The interior need not be sorted.

* Buffer 64 singleton packets. Move them on as a batch, even if
  some have already emptied. Count batches independently of contents.
* Whenever eight batches of the same generation have arrived, pool
  their remaining packets. Repeatedly find and remove the largest
  packet maximum by scanning the array. Take four in succession, or
  all that remain if fewer. Prepend each smaller list to the growing
  list. These new packets form one batch of the next generation.
* During that scan link every maximum to the preceding, larger one,
  **including across quartet boundaries**. These directed arcs live
  on edge IDs. Keep them even after an edge leaves.
* Grow along the first edge in the packet of least maximum, skipping
  stale internal edges. Cache the best packet over each suffix of
  levels. After a carry or packet exhaustion, rescan only the affected
  level and lower ones.
* At the stop mark the maxima of all remaining packets. Follow arcs
  to mark everything reachable, including through removed IDs. Save
  every unmarked remaining boundary edge as an exception.

For example if the child maxima in increasing order are 1 through 8,
the new maxima are 4 and 8. If both are marked, 4 certifies 5,6,7
by the links. If only 8 is marked, 5,6,7 may instead need saving.
In either case at most one quartet mixes marked and unmarked maxima.

## Why reachability suffices

For the proof imagine emitting the winning maximum at every take.
An edge that is a maximum now has competed as a maximum continuously
since insertion. Once buried under a larger maximum it must leave
before that maximum, even after further concatenations. A terminal
maximum therefore dominates every emission since its insertion.

Suppose x has this property and x → y. Before the link, y competed
from its own insertion as a maximum. After the link all emissions
are at most x and hence at most y. This proves the property along
every directed path, regardless of the chronological order of the
links. The [path proof](MST_RUNS.md#why-the-path-condition-holds)
now applies. No emission, timestamp or retired key is read by the
terminal check.

## Two budgets on the same tree

A generation j batch represents n = 64·8^j insertions. It has at most
p = 64·2^j packets, each with at most b = 4^j members. The initial
batch has generation zero. At a carry the input count is at most
eight times the previous cap, divisible by four **at the cap**, so
rounding the actual count up causes no problem.

Trace any unmarked surviving edge from its singleton to its final
packet. Its final maximum is marked. Charge it at the first carry
where its old maximum is unmarked and the new one marked. Along the
chain of child maxima the marks form a suffix, so only one quartet
can receive charges. Its largest child is marked. At most 3b edges
from the other children can be charged, for child capacity b. Thus the
total charge X under a batch satisfies

    256 X + 192 b ≤ 3 n.

The initial charge is zero. At a carry the eight child reserves pay
for 256·3b new charges and leave 192·4b as the new reserve. Summing
over maximal completed batches gives at most 3s/256 flags for s
insertions. The unfinished singleton buffer cannot create flags.

Count scanned array slots plus one per cache level visited, as in
the code. Charge each batch for creating it and emptying its packets
before the next carry. Creation examines at most (4p)² slots in
repeated maximum searches. A cache repair examines fewer than 20p
slots including level overhead, by summing seven batches per level
down the geometric series plus the singleton buffer. There are at
most 1+p repairs charged to a batch. Even charging the bottom buffer
insertions and singleton exhaustions to generation zero fits within
100p² scans per batch, excluding its descendants. The unfinished
buffer costs O(1) per insertion. Hence total scans W under a batch obey

    W + 100 p² ≤ 12800 n.

Eight child reserves of 100p² pay for the new work and reserve,
each at most 100(2p)². All splices take constant time, each packet
is consumed at most once, and each carry creates at most one arc per input packet. Thus the
terminal graph traversal costs O(s) using an array of mark bits.
[Lean](../../LinearMatroid/RunFrontier.lean) proves both ledger inequalities
together given the local charges. It also proves reachability safety
from the competition inequalities and the mixed-quartet bound from
closure along the chain. The correspondence with the code
and the RAM analysis are written arguments.

## Composition

Since 3/256 < 1/32, the [same graph reduction](MST_RUNS.md#from-pieces-to-total-time)
gives deterministic O(m+n) RAM time. It still uses tiny graph tables,
the Khanna–Putterman–Song comparison bound, Fredman–Tarjan on the
dense remainder and two Borůvka rounds. The packet code implements
only the frontier. Run `python3 scripts/check_packets.py` for independent
full-scan checks and candidate containment against Kruskal. Run
`python3 scripts/check_live_packets.py` to enforce the live-key interface and
comparison-free terminal scan. The graph test
driver deliberately uses slow exact subroutines.
