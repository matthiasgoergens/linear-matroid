# Forget the search history when building an MST

In the [full-array algorithm](MST_FLUSH.md), throw away the entire
frontier when the search stops. Remember only which vertices we found
and which one we reached last. Even the edges we grew along can go.

We need the exact MST T of the induced piece anyway. Root T at the last
vertex z. In one traversal compute D(v), the maximum edge weight on the
path from v to z, with the empty maximum below all keys. Save a boundary
edge e from v precisely when

    weight(e) < D(v).

Use ranks starting at one for the proof and break ties by ID. The
implementation compares edges directly. If z is an old contracted
vertex, its adjacency list can be huge. Skip it entirely since D(z)
is the empty maximum. Scan the new vertices before relabelling them.

This is the smallest exception set for the requirement that every
unsaved boundary edge can reach **this root** inside the piece using
cheaper edges. Indeed, removing a heaviest edge on the T-path gives a
cut with no cheaper crossing edge, by optimality of T. So D(v) is the
minimum bottleneck over all paths in the piece. Other contraction
criteria could allow fewer exceptions.

## Why the contraction is safe

Take any noninternal MST edge f that was not saved. Fix a cut it wins.
Colour the whole piece like z. Every unsaved boundary edge of weight
at most w(f) keeps its endpoint colours. Its inside endpoint reaches
z along internal edges strictly cheaper than f, none of which can
cross this cut. So f still wins after contraction and removal of saved
edges. An internal MST edge wins its cut restricted to the piece and
is retained in T.

## Why the test is cheap enough to pass

Start at one vertex. Expose each crossing edge at its inside endpoint.
Use [the same rows](MST_FLUSH.md), pairing consecutive packets in
sorted order of their maxima when a row fills. Take the front edge of
a packet of least maximum H. Discard stale edges, otherwise move to
the new vertex. The packet's maximum is last, so surviving members keep
their maximum. Stop at the size limit, attachment to a dead vertex or
exhaustion.

For the proof give each waiting edge three numbers

* w is its own weight.
* h is its current packet maximum.
* d bounds the bottleneck from its inside endpoint to the current
  vertex in the growth tree.

Initially h = w and d = 0. Always w,d ≤ h. At a take, the old
current vertex reaches the new one with bottleneck at most H. Indeed
the chosen edge's inside endpoint already reaches the old vertex at
cost at most H, and the chosen edge costs at most H. Replace each
surviving d by max(d,H), still at most its h. This is safe even for a
stale take. A pairing only increases h.

The useful trick is to prove a bound **simultaneously for every t**.
Count waiting edges satisfying

    h ≥ t    and    w < max(d,t).

An insertion adds zero. At a take the new count at t is exactly the
old count on survivors at max(t,H), since all had h ≥ H. Thus the
maximum count over t cannot increase. In one flush only a pair of
maxima a < t ≤ b can introduce new contributions at t. At most one
sorted pair straddles t. Only the lower packet can contribute, at
most 2^i items in row i. This argument needs no prediction of the
stopping time.

At the end set t = 0. Every flagged edge was exposed and survives,
since edges at z cannot be flagged. The growth tree provides a path
of bottleneck at most d, so D(v) ≤ d. Hence the count covers every
flag. With s exposures and row capacities 32(i+1)(i+2), the sum of
the flush charges is at most s/32 by [telescoping](MST_FLUSH.md#two-telescoping-bounds).
The old log check used d itself, so the new test can only save fewer
or equal numbers of edges.

## Total time and scope

The traversal and boundary scan take linear total time. Each edge is
exposed at most twice, giving at most m/16 extra candidates. Use the
[small exact MST tables and two exact Prim passes](MST_TABLES.md#the-other-table)
and [candidate reduction](MST_RUNS.md#from-pieces-to-total-time)
unchanged. The exploration table is optional. The direct rows give
deterministic O(m+n) RAM time with opaque comparable weights, using
[Khanna, Putterman and Song](https://arxiv.org/abs/2611.31187) for
small-graph comparison depth. The exact tables remain impractical.
The rows make approximate choices, so this direct algorithm still
shares an idea with soft heaps.

[Lean](../../LinearMatroid/RootAudit.lean) proves the simultaneous invariant
for arbitrary sequences of exposures, permutations, sorted pairing
passes and minimum-handle takes. The audit theorem combines it with
the row budget given the flush accounting and pointwise path bounds.
The root cut lemma assumes the cheap paths. The graph interpretation,
table algorithm and RAM time argument remain mathematical proofs.

Run `python3 -B scripts/check_root_audit.py`. It checks candidate containment
against Kruskal, verifies inclusion in the old log flags, then repeats
without logging. The test harness uses slow exact subroutines.
