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

In [packet_frontier.py](packet_frontier.py), every packet is a linked
list with a permanent handle at least as heavy as all its members.
Keys include edge IDs to break ties. Record the number of emissions
so far at each insertion.

* Buffer 64 singleton packets. Move them on as a batch, even if
  some have already emptied. Count batches independently of contents.
* Whenever eight batches of the same generation have arrived, pool
  their remaining packets. Repeatedly find and remove the **largest**
  handle by scanning the array. Take four in succession, or all that
  remain if fewer. Splice their lists and keep the largest handle.
  These new packets form one batch of the next generation.
* To grow, take the first edge in a packet of minimum handle. Record
  the handle as an emission, retaining it even if its owner leaves.
  Discard stale internal edges and continue. The cached minimum for
  each suffix of levels gives constant time access. After a carry
  or packet exhaustion, rescan only the affected level and lower ones.
* At the stop compute suffix maxima of emissions. Save each remaining
  boundary edge lighter than the suffix maximum since its insertion.

The [path proof](MST_RUNS.md#why-the-path-condition-holds) needs only
monotone handles and competition against every waiting packet. Both
hold here. The terminal scan tests the original weight of each survivor,
even if its handle has changed many times.

## Two budgets on the same tree

A generation j batch represents n = 64·8^j insertions. It has at most
p = 64·2^j packets, each with at most b = 4^j members. The initial
batch has generation zero. At a carry the input count is at most
eight times the previous cap, divisible by four **at the cap**, so
rounding the actual count up causes no problem.

For each carry imagine the largest emission from then to the stop.
A flagged survivor must cross this threshold at some carry by the
[trace argument](MST_RUNS.md#why-few-exceptions-remain). Only one
quartet can straddle it. Only the three lower packets in that quartet
can contribute, at most 3b survivors for child capacity b. Thus the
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
is consumed at most once, and the suffix check costs O(s).
[Lean](LinearMatroid/RunFrontier.lean) proves both ledger inequalities
together given the local charges. The correspondence with the code
and the RAM analysis are written arguments.

## Composition

Since 3/256 < 1/32, the [same graph reduction](MST_RUNS.md#from-pieces-to-total-time)
gives deterministic O(m+n) RAM time. It still uses tiny graph tables,
the Khanna–Putterman–Song comparison bound, Fredman–Tarjan on the
dense remainder and two Borůvka rounds. The packet code implements
only the frontier. Run `python3 check_packets.py` for independent
full-scan checks and candidate containment against Kruskal. The test
driver deliberately uses slow exact subroutines.
