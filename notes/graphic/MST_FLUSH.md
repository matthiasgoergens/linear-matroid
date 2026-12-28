# Deterministic MST by pairing full arrays

See the [simpler terminal test](MST_ROOT.md) to dispense with the log.

For deterministic linear **total time** with comparable edge weights,
we can replace the soft heap in [Pettie and Ramachandran, §3.2](https://web.eecs.umich.edu/~pettie/papers/jacm-optmsf.pdf)
by the following elementary search. As in [our earlier reduction](MST_RUNS.md),
we use [Khanna, Putterman and Song, Theorem 4.1](https://arxiv.org/pdf/2611.31187)
for the linear depth of tiny exact MSF decision trees. That theorem
concerns comparisons and has an independent proof, so there is no
circular appeal to the running time result.

The direct implementation still chooses approximate minima. It has no
soft heap dependency, corruption reports, meld, witness graph, sorted
runs or insertion counter. For a literal ban on approximate queues during
execution use the [finite game](MST_RUNS.md#eliminating-even-the-run-structure-at-execution-time).
The construction below also witnesses the required game depth.

## The search

A packet is a linked list of exposed edges with its heaviest edge last.
Break ties by ID. Write S=32. Row i, starting at zero, has space for

    B(i) = S(i+1)(i+2) packets.

* Put each newly exposed edge in row zero as a singleton.
* Whenever a row fills, sort its packets by last edge. Empty the
  row, concatenate consecutive pairs, smaller packet first, and put
  the resulting packets one by one in the next row. Finish all
  resulting flushes before continuing the graph search.
* Choose the smallest last edge across all packets. Log that last
  edge as the **emission**, take the first edge of its packet and
  remove the packet if empty. Skip stale internal edges. Otherwise
  grow along the edge as in [the local search](MST_RUNS.md#searching-from-one-vertex).
* At the stop, read the exposure and emission log backwards, keeping
  the largest emission seen. Save each surviving boundary edge whose
  weight is below this maximum when we reach its exposure.

For example if the sorted packets are [2], [10], [11], [12], the
first take emits 10 and uses 2. The next take can still use 10,
unless new arrivals intervene. More generally the front need not
even be the lightest member of its packet. Only the maximum matters.

## Why this works

A waiting edge's packet maximum can only rise. Every emission during
its wait is at most its then maximum. These are exactly the hypotheses
of [the path induction](MST_RUNS.md#why-the-path-condition-holds).
Thus between the inside endpoints of two unsaved boundary edges the
growth path costs at most the heavier of the two, in maximum edge
weight. A cycle through the contracted piece expands without losing
its heaviest edge if that edge was uniquely heaviest in the contracted
cycle. This lets us retain just the local MSFs, the residual MSF
and the saved edges. The growth tree itself is disposable.

Consider any saved edge and a later emission exceeding its weight.
Follow the edge up to that emission. Its packet maximum must have
crossed the emission value. To charge just once per flush, use at
each flush the maximum T of **all** subsequent emissions. While
the current packet maximum is below a future emission, that emission
must occur after the next flush involving this packet. Continue until
the old maximum is below T and the new maximum at least T. Such a
flush exists since the packet survives to the end. Only one adjacent
pair can straddle T, and only its lower packet can be charged. This
uses the same [trace argument](../../LinearMatroid/RunFrontier.lean) even
if several rows flush during one insertion.

## Two telescoping bounds

For s exposures, row i receives at most s/2^i packets, each of size
at most 2^i. Every flush consumes B(i) arrivals. Thus at most

    sum_i 2^i s / (2^i B(i))
      = (s/S) sum_i (1/(i+1) − 1/(i+2)) = s/S

edges need saving. This is a bound at the chosen stopping time.

Cache the minimum packet of each row and the best among that row and
all higher rows. A row change costs O(B(i)) to rescan locally and
O(i+1) to repair suffix minima below it. A take leaving a packet
nonempty costs O(1) since its last edge stays put. Each packet pays
for its arrival and eventual removal. Even quadratic sorting of a
full row fits this charge. Allocate rows on demand. The sum of row
capacities charged to arrivals is at most

    s S sum_i (i+1)(i+2)/2^i = 16 S s.

Indeed P(i)=2i²+10i+16 satisfies P(i)=(i+1)(i+2)+P(i+1)/2.
[Lean](../../LinearMatroid/FlushFrontier.lean) proves both finite bounds
together by induction over the arrival and flush counts. The work
measure counts capacities, not individual RAM instructions.

## Composition and checks

Each edge is exposed at most twice. Hence at most m/16 extra edges
enter the final candidate graph. [The rest of the reduction](MST_RUNS.md#from-pieces-to-total-time)
is unchanged, including the dense exact solve, precomputed decision
trees, and two Borůvka rounds leaving at most 5m/16 edges per
connected input. This gives deterministic O(m+n) RAM time. The
preprocessing is asymptotically affordable and impractical.

Run `python3 -B scripts/flush_frontier.py` for the reference implementation
and tests. The graph harness compares candidate containment with
Kruskal on multigraphs. It uses deliberately small S as well as 32
to stress the errors. The Python harness uses sets, integer ranks
and slow exact subroutines. In the RAM algorithm edge IDs index live
bits directly. The full implementation and graph composition remain
written proofs.
