# Two candidates suffice when the total price error is small

Take p keys in unknown strict order and q known nonempty subsets called
queries. For each query Q let m(Q) be the position of its minimum.
Suppose a D-bit menu contains integer prices with

    m(Q) ≤ P(Q) ≤ p,     Σ_Q |{x in Q : pos(x) < P(Q)}| ≤ E.

**Theorem.** All exact minima can be found deterministically in
O(p+q+D+E) comparisons. E need not be supplied. More precisely an
input-dependent error sum for any valid record pays for that input.
The unweighted search can be enormous. Reverse the order for maxima.

Unlike [parking with a fixed threshold](PARKED_EXTREMA.md), the errors
may all occur in a few queries. Even when every price lies between
the first and kth keys this improves the cost to O(p+D+kq).

## A comparison that cannot be wasted

Use the sorted chain, pending keys, strict endpoints a(x),h(x) and
rank-tree forecasts of the parking algorithm. Each query now has a
shrinking candidate set, initially the whole query. Only candidates
can activate a key. Use activation threshold **two** throughout.

Choose an active key x of earliest lower endpoint a, witnessed by
query Q. There is at most one pending candidate of Q with lower
endpoint strictly before a. Indeed it must be inactive and the one
of larger upper endpoint among any two would be active. Test it
against a if present, and inspect the earliest inserted candidate.
If one is at or before a, resolve Q by taking the cheapest among
these checked candidates. Close Q and choose again.

Otherwise all candidates are after a. By activation, x and some
other pending candidate both have upper endpoints at most h=h(x).
Compare them and **remove the loser from Q only**. This preserves
the original minimum. Make a slot probe of x even if x just lost.
At the end, when no active key remains, each query has at most one
pending candidate plus any inserted candidates, so finishing costs
at most one comparison per query.

## Paying for a probe

For each price record take the largest price in (a,h) over all
**original** queries containing x, even closed ones. If one exists,
vote for the slot immediately before that price. Otherwise vote for
the first slot inside the bracket. An inconsistent guessed rank
tree can be dropped. Use the same 3/4 quantile, left halving and
right quadrupling as [before](PARKED_EXTREMA.md#how-to-be-wrong-only-a-few-times).

Fix a true record and compatible rank tree for a finite run prefix.
Call a probe valid if the record has a price inside the bracket.

* At an **invalid** probe, the witnessing P(Q) is at least h since
  a < m(Q) ≤ P(Q). The removed candidate comes strictly before h.
  Its incidence pays for this probe. Each incidence disappears at
  most once, so there are at most E invalid probes. The fallback
  vote is the leftmost admissible slot. On a left miss it can be
  penalised only if that slot was tested, which is impossible since
  x is strictly after the lower endpoint.
* At a **valid** probe, a left penalty uses an incidence whose price
  is strictly above x and strictly above its new upper endpoint.
  It cannot pay another left penalty. This is a separate use of
  the error sum. A right miss without a boost leaves all incident
  prices below h at or before the new lower endpoint. There can be
  no further valid probe for this key since its bracket only shrinks.

With L,R left and right misses and B true boosts, we therefore have

    R ≤ B+p+E,     2^(−D−2p−1−E) 4^B ≤ total mass ≤ (7/8)^L 2^R.

Thus L+R = O(p+D+E). Each probe, insertion or closure costs O(1).
The bound applies to every finite prefix, proving termination.

## Application to incidence graphs with stars on both sides

Fix k ≥ 2. In the bipartite incidence graph, call a connected
induced subgraph a witness if it has at most k+1 vertices on each
side and a vertex of degree at least k on **each** side. Suppose
there are no t vertex-disjoint witnesses with no edges between them.

**Corollary.** Deterministic O_k((p+q) log₂(2t)) comparisons suffice.
This allows unbounded disjoint stars centred on keys alone, and
unbounded disjoint stars centred on queries alone.

Run the [heavy-key scan](HEAVY_EXTREMA.md) in imagination. Process
keys in increasing order. Accept a key if it belongs to at least k
uncovered queries, assigning all those queries to it. Each skipped
key belongs to fewer than k queries then uncovered. Let w(Q) be
the assigned key of a covered query. Call an incidence early if
the key precedes w(Q), including every incidence of uncovered queries.
There are at most (k−1)p early incidences. Every one is a skip.

Send the masks of accepted keys and covered queries, and counts
of assignments per key. These recover w, the first incident accepted
key at every covered query. Send the early incidence counts by key
and by query. These too recover the full relation. For any given
row lengths the actual prefixes uniquely minimise total position
over the allowed incidences, and matching column counts would tie.
Similarly send the per-key multiplicities for the first k keys of
each query of size at least k. All this costs O_k(p+q) bits by unary
encoding. No orders within those k-sets are needed.

Price small or uncovered queries at p. For each remaining Q use

    [m(Q), max(position of kth key in Q, pos(w(Q)))].

This gives E ≤ (k−1)(p+q). Every incidence before its price is
either early or among the first k−1 of its query.

To price the intervals, give Q a witness with its first k keys
and w(Q) on one side, Q and k publicly chosen queries assigned to
w(Q) on the other. These form a connected witness since w(Q) lies
in Q. Draw an arc i → j between distinct intervals if any witness
key of j belongs to query i itself, or belongs **non-early** to
one of i's chosen assigned queries. Then m(i) is at most the upper
endpoint at j. For an assigned query the connecting key is at or
after w(i), which proves the inequality even when it is outside i.

In an independent set the w's are distinct, so the chosen assigned
query sets are disjoint. The only possible cross incidences come
from early keys in those assigned queries. Each witness sends at
most (k+1)(k−1) such conflicts to other witnesses. Forget directions
and extract greedily an independent subset of size at least a
1/(2(k+1)(k−1)+1) fraction. This works in every induced subgraph
by average degree. Absence of cross incidences implies disjointness,
since every vertex of a witness has an internal neighbour. Thus
the original interval graph has independence number less than
(2(k+1)(k−1)+1)t. The [interval coding lemma](../prices/CIRCUIT_PRICES.md#1-intervals-with-weak-precedence-constraints)
now gives D = O_k((p+q) log₂(2t)), proving the corollary.

Deleting up to j incidences at every query increases the permitted
packing bound by at most a factor 2j(k+1)+1. Indeed, on restoring
those edges each witness sends at most j(k+1) new conflicts, while
its internal connectivity and degrees persist. Thin as above. In
particular any fixed number of successive minima costs the same
asymptotic bound.

[Lean](../../LinearMatroid/TotalExtrema.lean) checks preservation of
the minimum, the invalid-incidence charge and the comparison budget
given the mass bounds. The simultaneous coding and witness packing
arguments are written proofs. For the matroid application see
[connected witnesses](../sampling/MIXED_FILTER.md).
