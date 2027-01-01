# Unit quotas, two supports and directed paths

[Trimming private assignments](../certificates/SWITCH_LISTS.md) gives a linear result when the switched edges have short lists on at least one side.

In the [projected row model](QUOTA_CORNERS.md) suppose every
row touches at most two hidden coordinates. Visible row matroids
are arbitrary. There are m visible keys, h hidden coordinates and
k minority occurrences in the final visible basis.

* If every quota is one, **the correction to the row optima is
  a frame matroid** in reversed order. The same holds by duality
  for quotas d_z−1. Each orientation gives O(m + √(m(k+h)))
  expected ordinary solver volume and extra comparisons. This
  removes the repeated hidden charge even on dense incidence
  graphs. Once given the endpoint bases, the correction needs
  only O(m log²(2+h/m)) expected comparisons without any oracle.
* Mixed quotas in {1,d_z−1} give two frame corrections and one
  final ordinary solve of at most h labels. Even with just rank-one
  pairs and singletons these projections include **every gammoid**.
  Conversely every projection of rank-one rows is a gammoid.

The second assertion explains why a direct extension from one
orientation to both would be interesting. The ordinary call in
the mixed case can still be the whole original problem.

## Build a basis of markers

First let all quotas be one. At zero quotas solve for the greedy
visible basis A in the direct sum of rows. By quota monotonicity
all final winners belong to A. We need the dual of the target
restriction to A, of rank at most h. We will construct an extension
with an explicit sparse basis.

In each row restrict the visible labels to Aᵢ. Extend Aᵢ to a
basis Eᵢ = Aᵢ ∪ Dᵢ of this row with the hidden labels present.
Use new visible auxiliary labels Dᵢ parallel to the hidden labels
used for the extension, keeping the hidden originals. Add one extra
rank-one row per hidden coordinate z, containing its hidden copy and
a private visible marker. Project with the same unit quotas and
dualise. Call this matroid T.

Writing E for the union of the Eᵢ and H for the marker index set,
the rank of X ⊆ E together with markers P ⊆ H is

    min_{Z ⊆ H} [ h−|Z| + |P ∩ Z|
                 + Σᵢ (rᵢ((Eᵢ−Xᵢ) ∪ Zᵢ) − |Eᵢ−Xᵢ|) ].       (1)

Indeed in the primal complement the marker rows cost
h−|P|+|P ∩ Z|. The unnormalised full primal value is |E|, since
every Eᵢ spans its row and Z = H is optimal there. Subtract this
value and add |X|+|P| for duality. Contract D in T and delete the
markers to obtain exactly the requested correction. In the primal
this deletes the auxiliaries and contracts the markers, so the
marker rows contribute the same constant h for every Z.

At X empty the sum vanishes and (1) gives |P|. Taking Z empty
shows the total rank is at most h. Thus the markers form a basis.
For x in row i, let P consist of the hidden coordinates in that
row. Try Z = H−P. The row i summand is zero by independence,
and all other summands vanish. Hence x lies in the span of at
most two markers. More precisely we can take as P just those
hidden elements not spanned by Eᵢ−x, so the proof also works
for larger rows when each extended basis element occurs in at
most two fundamental circuits of hidden elements.

This construction uses only matroid ranks. In particular no
representation of a visible row over a field is required.

## Contract and nominate

Maintain an auxiliary basis with supports of size at most two in
an extension of the live matroid. On contracting a nonloop x,
take a minimal support and drop one essential marker b in it.
The remaining markers form a basis in the contraction by basis
exchange. The dropped marker is now spanned by the other support
member, if any. Replace b in each other support accordingly.
Supports do not grow past two. Loop contraction and live deletion
need no change. This handles the initial contractions of D too.

At rank r take minimal supports. At most 2r markers are active,
since the supports of any live basis together span every live
label, and minimal support in a basis is unique. At least r are
active by rank. Find the cheapest incident occurrence per active
marker. It wins because all earlier labels lie in the hyperplane
spanned by the other markers. At least r/2 distinct winners are
found. Contract them and repeat.

For r > m one round costs O(m log₂(2+r/m)) expected comparisons
by [batched set extrema](../../THEORY.md#verification-and-sampling),
using the first public occurrence for a key within each request.
Halving down to rank m costs O(m log₂²(2+h/m)). At rank at most m
use [whole-key sampling and contraction](../graphic/LABEL_FILTER.md#what-is-special-to-graphs)
for O(m+r) further comparisons. Its only class requirement is
exactly the rank drop in every minor proved above.

The endpoint vote minority mass is at most k+h since at most h
winners change. [Retirement](RETIRE_VOTES.md) supplies the endpoint
bases. Use log²(2+x) = O(1+√x) for the stated bound.

## Mix the two orientations

Assign each coordinate to a low or high side according as its
quota is one or d_z−1, resolving ties arbitrarily. First solve
the common corner with low quotas zero and high quotas d_z.
Raising the lows gives a lower basis, and lowering the highs
from the common corner gives an upper basis. Pin the unchanged
coordinates and apply the preceding construction in the appropriate
orientation. In the dual the common corner basis is complemented.
The true basis lies between these two by monotonicity, and the
two rank changes sum to at most h. Contract the lower basis and
delete everything outside the upper basis. Solve the disagreement
minor directly. Its volume can be charged at the actual rank gap
instead of h.

## Why directed paths appear

A gammoid has source labels at vertices of a directed graph.
A set is independent when it can be linked to a specified terminal
set by vertex-disjoint directed paths, allowing paths of length
zero. Split each vertex v into hidden bits v_in and v_out with a
unit arc from in to out. Every graph arc becomes a unit arc from
out to in. Add an arc from each visible source label to its input
bit, and an arc from each terminal output to a fixed sink.

For an arc a → b add a rank-one pair. Subtract one unit of quota
at the head. For arcs to the fixed sink use a singleton at the
tail. This represents the directed cut cost exactly because

    (a OR b) − b = a(1−b).

Each input bit has just one outgoing arc, hence quota d_z−1.
Each output bit has one incoming arc, hence quota one. Endpoint
quotas may be pinned. With the visible source bits fixed by the
queried set, minimising over hidden bits gives the minimum cut.
An unselected source contributes zero regardless of its neighbour.
Equivalently include a unit arc from a super-source to each selected
input. Integral flow decomposes into paths and cycles, and the
split arcs enforce vertex disjointness. The rank follows from
max-flow min-cut. At empty input the minimum is zero.

Conversely for arbitrary rank-one rows discard loops, adjusting
out-of-range hidden quotas by pinning. Give each row a node with
a unit exit to the sink. Give each participating hidden coordinate
a unit arc to that row, and inject each selected visible occurrence
by its own unit source arc to its row. Also put q_z permanent source
arcs into each hidden node. Minimising the row node's side costs
the minimum of one and the number of selected incoming tails,
exactly its rank. The permanent arcs contribute Σ q_z − q(Z).

Compute a maximum integral flow on permanent arcs alone. In its
unit residual graph add the selectable source arcs. Every cut has
lost precisely the old maximum flow value, by net flow across the
cut, so the new maximum flow is the normalised projected rank.
Paths can be taken simple, hence never return to the super-source.
There is no augmenting path using only permanent arcs. Delete the
remaining old arcs incident to the super-source and discard arcs
leaving the sink. The selectable source arcs now link by edge-disjoint
paths to the arcs entering the sink. Use the directed line graph
(one vertex per arc and adjacency for concatenation) to turn this
into a gammoid. Discarded visible loops can be isolated sources.
Thus rank-one projections have exactly this expressive power,
already attained by mixed pairs and singletons.

[Lean](../../LinearMatroid/QuotaFrame.lean) checks the marker,
pivot, nomination and cut arithmetic. The [small check](../../scripts/check_quota_frame.py)
tests 216 marker corrections and all 4,096 graph, source and
terminal choices on three vertices without self-arcs. The structural
proofs and comparison algorithms above are written arguments.
