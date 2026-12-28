# Deterministic MST with a terminal check

See also the [unsorted packet implementation](MST_PACKETS.md) with quadratic scans and a linear total budget.

Can we dispense with soft heaps? Here are two versions of a replacement
for Partition in [Pettie and Ramachandran, §§3–5](https://web.eecs.umich.edu/~pettie/papers/jacm-optmsf.pdf).
Both give deterministic O(m+n) total time on a RAM with opaque comparable
weights, using the linear **comparison** theorem of
[Khanna, Putterman and Song, §4](https://arxiv.org/abs/2611.31187)
for tiny exact subproblems. Break ties by edge ID throughout.

* The direct version merges sorted runs of groups. It needs neither a
  soft-heap theorem nor witnesses nor online corruption reports. It is
  still an approximate priority mechanism, closely related to
  [Soft Sequence Heaps](https://epubs.siam.org/doi/abs/10.1137/1.9781611976496.2).
  Calling this version unrelated to soft heaps would be misleading.
* The table version executes a graph exploration strategy with no
  approximate queue at all. The runs prove a bound on the depth needed
  in a finite game. The table construction looks only at the graph
  specification. It shares the impractical preprocessing of the original
  optimal MST algorithm.

The [reverse scan](#a-comparison-free-terminal-check) needs only group IDs
to find the exceptions. It makes no weight comparisons after stopping.

The useful freedom is that a search can discover all its exceptions
**after it stops**. We do not need to identify a single exception while
choosing the next vertex.

## Searching from one vertex

Work in a graph in which earlier pieces are already contracted and
their exceptions removed. Call those contracted vertices dead.
Start at a live vertex. Upon reaching a live vertex, expose all its
edges to vertices outside the current search. Repeatedly take an
exposed edge, skipping stale internal edges. Grow along a crossing edge.
Stop at the size limit, upon reaching one dead vertex, or on exhaustion.
Do not expose the last vertex if stopping immediately.

Here is the whole local specification. Return a tree of growth edges
and a few exceptional boundary edges. For every two remaining boundary
edges x,y, the path between their inside endpoints must have no edge
heavier than max(x,y). Edges at an unscanned last vertex are allowed.
A boundary edge here goes from the piece to a vertex outside it.

Why does this suffice? Contract the piece and delete the exceptions.
If a remaining edge loses on a cycle through the contracted vertex,
expand the cycle via the specified path. The same edge still loses,
by strict weights. Internal edges need only be retained in a local
MSF. This proves the usual candidate containment, one contraction at a
time, with no assertion that growth edges are globally optimal.

### A cut proof of the same reduction

Fix any edge e of the current MSF. Removing it from that forest
gives a cut across which it is uniquely lightest. If flagged, save
it. If internal, restrict the cut to the piece. It still witnesses
membership in the local MSF. Otherwise we need the cut after
contraction.

Look only at unflagged boundary edges of weight at most w(e),
including e itself if applicable. Their inside endpoints all lie on
one side of the cut. Indeed, paths between them have maximum weight
at most w(e) and cannot use e, which is noninternal. Thus each path
is strictly cheaper and cannot cross the cut. Colour the whole piece
with this common side, choosing arbitrarily if the list is empty.
This preserves both endpoint colours of every unflagged noninternal
edge of weight at most w(e), including edges entirely outside the
piece. The cut descends to the contraction and still certifies e.
This is the argument formalised in `RunFrontier.descend`, given the
cheaper paths. It also works in disconnected residual graphs.

## The run construction

A run is a sorted list of groups. A group carries an upper bound called
its handle, initially the weight of its only member. Keep this handle
even if that member leaves. Use a base-four insertion counter.

1. An exposed edge creates a singleton run at level zero.
2. Four runs at level i merge by handle into one at i+1. Keep the groups
   unchanged through level 2. At each higher output level, pair adjacent
   groups in sorted order, concatenating their lists and retaining the
   larger handle. An unpaired group stays alone. Even empty runs occupy
   their counter slots.
3. Take any edge from a group of minimum handle. Record that **handle**
   as the emission. Remove empty groups. A survivor's handle never falls.
4. At the end, flag a surviving exposed boundary edge if an emission
   after its exposure exceeded its weight. A backwards maximum scan
   answers all these queries. Ignore stale edges.

### Why the path condition holds

Number vertices by arrival. Write B(i,j) for the maximum emission
after i joined through the step bringing in j. For i < j the path from
i to j has maximum original weight at most B(i,j).

Induct on j. Let p be the parent of j. The new edge weighs at most its
emission. For p ≥ i use induction on the path i to p. For p < i the
new edge was waiting throughout (p,i]. Each emission then was at most
its then handle, hence at most its final handle when taken. Consequently
B(p,i) ≤ B(i,j), which pays for the path p to i. The empty path costs
nothing. Now the earlier of two boundary endpoints was scanned, and
its unflagged edge dominates B(i,j). Equal endpoints need no argument.

**Why recording the edge itself fails.** Use pairing already at level
one for this small example. From the root expose edges of weights
2 to b, 10 to a, and 11 and 12 to leaves. Take 10 from the first pair,
leaving 2 under handle 10. From a expose 5 to z and 13,14,15 to leaves.
Now 5 has handle 13. Take 2 and stop upon reaching b. There is also
an unexposed edge of weight 6 from b to z. Recording 2 would spare 5.
Contraction then discards 6 in favour of 5, yet the cycle's true loser
is 10. Recording 10 flags 5.

### Why few exceptions remain

For each merge fix a single threshold T, the largest emission from
that merge to the end of the search, or minus infinity if none.
This is only a proof device. Follow a flagged survivor starting with
its singleton. Its handle is below the largest future emission.
That emission cannot occur while this run is current, since the
survivor competes. It must lie beyond the next merge. So at that
merge the old handle is below T. If the new handle is still below T,
repeat. Eventually the handle crosses T, since the survivor competes
until the end.

Among all adjacent pairs at that merge **only one** can straddle T.
Only its lower group can be charged. A run at level 2+j represents
16·4^j historical insertions and has groups of size at most 2^j.
With s exposures the total charged is therefore at most

    Σ_{j≥0} s · 2^j / (16 · 4^{j+1}) = s/32.

There is no lifetime bound on flags from repeated audits.

### A comparison-free terminal check

We can throw away the emission log and the exposure times. We can even
keep every group maximum alive by taking it last, concatenating the
lower list before the higher list at each pairing. Then each contest
is an exact comparison of maxima of still nonempty batches. The edge
taken can be cheaper than the winning maximum. Emissions remain useful
in the proof.

Keep a record of each pairing pass, in increasing order of output
handles. Each record gives the output group ID and the two input IDs
in lower, higher order. Give an unpaired group a record with just
the higher input. Unchanged groups at exact levels need no records.
Exhausted groups leave their records behind.

At the stop, mark every nonempty current group safe. Visit the passes
in reverse chronological order. Within each pass scan **forwards**.

    seen = false
    for (output, low, high) in pass:
        if safe[output]:
            safe[high] = true
            if seen and low exists:
                safe[low] = true
            seen = true

All bits start false except the terminal marks. Flag surviving boundary
edges whose original singleton has no mark. IDs suffice throughout.
The marks are conservative. For instance, stopping immediately after
the first pairing flags its first lower group even with no emissions.

**Safety.** A marked group has a handle at least as large as every
emission since its creation through the end of the search. A marked
terminal group competed that whole time. Working backwards, a higher
child inherits the parent handle. A lower child marked by the scan
dominates the handle of an earlier marked output in the same pass,
since the pairs came from a sorted list. In both cases the child's
handle covers every emission from the merge onwards. It also covers
the child's own lifetime before the merge, when it competed. Thus
a marked singleton covers all emissions since exposure, exactly what
the path proof requires. The argument works even if a group loses its
original maximum and retains a handle.

**Budget.** Count only edges still present at the stop. At a merge,
an unmarked output passes its already uncovered count to its children.
Among marked outputs, only the first can lose coverage, and only in
its lower child. This costs at most one old group per merge. No suffix
assumption about the marks is needed. Starting with zero uncovered
survivors, the same geometric sum gives at most s/32 flags. The
records and their traversal take linear space and time by the group
count below. In particular the check makes **zero weight comparisons**.

### Direct running time

Concatenate lists in constant time. The number of groups in a newly
created level 2+j run is at most 16·2^j by induction, even with
partial consumption. Merging therefore costs O(s) in total. Cache the
minimum head over each suffix of levels. An insertion carrying to
level i, or the exhaustion of a group at i, repairs levels i down
through zero in O(i+1). A partial take changes no handle. Charging
every created group once covers all exhaustions, with convergent
sum O(s Σ (j+1)/2^j). The terminal scan is linear too.

## From pieces to total time

Process connected inputs separately, ignoring isolated vertices. Let
r be at least 2 and of order log log log n with base two logs, rounded
up. Initially mark every vertex of degree greater than r dead as a
singleton. There are at most 2m/r of these. Grow pieces with limit r.
On attachment assign all new vertices the existing dead label. Otherwise
give them a fresh dead label. A piece stopping early by exhaustion
without attachment has no residual boundary, so its contracted vertex
can be omitted. Hence at most (2m+n)/r nonisolated vertices remain.
The Fredman–Tarjan dense procedure used in PR §2.3 takes O(m+n)
time here. Its nominal edge budget can be a constant times the
original m, even if few edges survive. Equivalently pad the residual
graph with heavier parallel edges to the required density when nonempty.

Each original edge is exposed at most twice. Remove each flagged
boundary edge immediately, keeping it as a candidate. This contributes
at most m/16 candidates. Earlier dead vertices never need rescanning.
A piece's internal graph consists of edges among the new vertices
and possibly edges to the one attached dead label. Recover these by
scanning the new vertices again before relabelling. Ignore earlier
exceptions, collapse parallel edges to the lightest and use local IDs
and touched lists, so this costs linear total time. In particular no
dynamic connectivity structure is needed.

Keep the exact local MSFs and the exact residual MSF. Together they
have at most n−1 edges by telescoping the contractions. As in PR,
use precomputed optimal comparison trees for the simple local graphs.
By KPS their executed depths sum to O(m). A local adjacency encoding
has O(r²) bits and fits in a RAM word. Build it by setting bits on
the scan and keep a reusable direct index for the edge handles. The
tree outputs only selected edges. Thus sparse pieces do not incur an
r² initialization cost apiece.

The candidate graph contains the true MST. Two exact Borůvka rounds
on it contract to at most n/4 vertices unless done. The **whole candidate graph** spans by MST
containment. Thus if work remains, contracting n−n' edges leaves
at most n'−1+m/16 edges after discarding loops. Since n ≤ m+1
and 4n' ≤ n, this is at most 5m/16.

The forests alone need not span. For example, take a star with 64
edges weighted 1 through 64, and attach 64 further leaves to the
neighbour at weight 2. At limit 64 that neighbour starts dead.
Grow from the centre and take 2 first from the pair (1,2). The
search immediately stops. Edge 1 is a flagged bridge, so the
forests alone miss its leaf. This example is a regression test.

All bounds here concern
total work, including graph scans, on a RAM with word-size addresses.

## Eliminating even the run structure at execution time

Here is an optional way to spend the same asymptotic preprocessing
budget as PR. The degree cutoff makes each search a finite game with
at most r² exposed edge IDs. The game starts with the first exposure.
A move may compare two exposed weights or grow along any still crossing
edge. After growth the environment identifies the now internal IDs
and announces a stop or the next batch of fresh IDs. It cannot stop
prematurely except by attachment or exhaustion. A stop at the limit
also identifies the internal IDs. The controller knows which vertex
introduced each ID. It pays one per comparison and can compare after
stopping. Its final output lists at most s/32 exceptional surviving IDs.
For every other surviving ID require that its weight dominates every
tree path from its introducing vertex to a later vertex. This stronger
condition handles unknown edges at the final vertex. It is checked
against every total order consistent with the answers. No queue
operations or approximate keys occur in the specification.

Search for the smallest integer c admitting a strategy using at most
c(s+1) comparisons on **each** completed play, where s counts exposures
on that play. The runs above witness a universal constant, including
the terminal scan. For an explicit polynomial search cap one can also
use exact repeated scans with c = O(r²). Bound the horizon using this
cap. There are at most exponentially many histories in a polynomial
in r, including all subset announcements and orders. Even enumerating
all strategies and checking them takes at most

    2^{2^{poly(r)}} = n^{o(1)}.

At runtime follow the strategy with local edge IDs. Build announcements
by linking each fresh ID into a list at its outside endpoint (using
the contracted label for dead vertices). Upon arrival, consume that
list, even at the last vertex. Clear touched lists at search end. A subset fits in one word, and direct transitions
and comparison nodes take constant time. Empty batches cost constant
time per vertex. This uses no search-time run structure. Precompute
for all needed sizes up to the initial limit once, including the exact
MSF tables. Small n can use a fixed base case.

## Checks and scope

[Lean](../../LinearMatroid/RunFrontier.lean) proves the survivor threshold
argument on traces, the local crossing and budget inequalities, and the
path induction given the competition inequalities. It also checks
the reverse scan’s local safety and budget invariants,
the cut recolouring step and the final 5m/16 arithmetic. The implementation
invariants, graph reduction and RAM bound above are mathematical proofs,
not end-to-end Lean theorems. [Reference checks](../../scripts/check_run_frontier.py)
use slow scans and Kruskal to isolate the candidate containment test.
They check that the structural flags cover the weight-based audit and
use the structural flags for the graph reduction. They include earlier pairing levels to exercise errors on small inputs.
No priority claim is intended.
