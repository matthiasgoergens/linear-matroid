# Linear bits cover all exchanges at logarithmic-star multiplicity

[Changing the packet basis](../general/PACKET_DATES.md) can encode Ω(n log₂ H) bits in the splits alone on simple graphs. A joint code pays only for the mask changes beyond linear cost.

Put H = 1 + log* n, using binary logs. Fix any bipartite graph on
n labels, oriented from rows to columns. An unknown strict order
makes every edge point forward. In a **truthful list** of distinct
labels, every row preceding a column must actually be cheaper than
it, including nonedges. The list covers those forward pairs.
There are no requirements within a side.

**Theorem.** There is a public menu of 2^O(n) list families such
that every compatible order admits a family satisfying all three
conditions.

* All its lists are truthful.
* They cover **every edge simultaneously**.
* Each label occurs at most O(H) times.

At a matroid optimum take the rows to be the winners and the edges
to be feasible exchanges. The graph itself can then be specified
in n more bits by the basis mask. There is no restriction on the
matroid. The result concerns descriptions, with no efficient
construction required. It does not give the algorithm the correct
menu index.

**Sharp tradeoff for a matching.** For any integer b from 1 to H,
a family covering any specified matching can be chosen with at
most b occurrences per matched endpoint, no others, from a menu of

    2^O(n log₂(2H/b))

entries. Indeed enumerate each label's occurrences in the family
above and group them in chunks of b. For each matched endpoint
specify the chunk containing its occurrence in a list covering
the matched edge, using the same witness list at both ends.
Specify blank for unmatched labels. Take the resulting sublists.
This also works for t arbitrary requested edges at volume ≤ 2bt
and description length O(n + t log₂(2H/b)) by sending a sequence
of chunk numbers per label with unary counts.

The [sibling order lower bound](SIBLING_ORDER.md) matches the bit
bound when b = o(H), even for a fixed positive fraction of a
perfect matching on binary matroids. It also forces Ω(nH) volume
at O(n) bits in general. The previous [forest lists](FOREST_LISTS.md)
bound attained the b=1 endpoint, with O(n log₂(2H)) bits for the
entire hierarchy. We save the factor log H in the hierarchy by
removing the dates of **all** small terminal components.

## 1. Release small groups of columns together

Work on a connected component at a time. Set

    k = ceil(log₂(8H)),       B = C k⁶,

with C a sufficiently large absolute constant. At a node of size
m > B put L = ceil(log₂ m) and a = k L³. Stop at m ≤ B. Keep k
fixed throughout the tree. Positions are one-based. The following
construction, including its clock, is for the encoder.

At time t from 0 through m, keep just rows with position strictly
greater than t and **all** columns. Use the original node graph
for this definition, independent of any subsequent deletions.
Let P_t(y) consist of the columns in the component of y. Release
y at the first time t(y) when |P_t(y)| ≤ k. Release the whole
set P_t(y) as one packet. Components only split, so its members
have the same first time and these packets partition the columns.

At a positive release the row p at that time touches the packet.
Indeed its removal split a component containing more than k
columns and each new piece touches the removed vertex. Put

    key(packet) = greatest public ID of a column in it adjacent to p.

At zero use the greatest column ID in the packet. Process in
increasing (time,key) order. Three facts are useful.

1. **Each column is dearer than its release time.** At a positive
   time, just before release it was in a component with more than
   one column, so it had an incident row still present. That row
   had position at least the release time and was cheaper.
2. **A row touching two different packets is no later than the
   earlier release.** Otherwise it would link the two columns
   at the earlier time.
3. **No neighbour of a positive release row p was released before
   p's time.** While p is present, every neighbour is connected
   to the packet about to be released, still in a large component.

These facts allow the very same row to release many packets. It
matters that we use the greatest ID of a *neighbour* of p.

## 2. Close on a packet

Start with the rows present. Insert the packets in the order just
defined. If the new component exceeds a vertices, remove it as a
closed block, calling this packet its trigger. A packet stays
connected during insertion. Its connecting rows are later than
its release, so by fact 2 they could not have been taken by an
earlier packet. The remaining components at the end are terminal.
Number the closed blocks in order, giving each its trigger time
as cutoff. Put the terminal components last.

All crossing edges point from earlier blocks to later ones.
In fact if x → y crosses from block i, then x has a neighbour u
internal to i, and y was inserted after i closed. By facts 1 and 2,

    position(x) ≤ t(u) ≤ cutoff(i) ≤ t(y) < position(y).       (1)

For each closed block delete its trigger columns and take connected
components. Together with the terminal components these are the
children, all of size at most a by the rule before insertion.
Recurse on their induced graphs. No compatibility between packet
clocks in different calls is needed.

## 3. Recover every small terminal without its date

Temporarily attach each terminal component U of **total size**
at most k to the last closed block i sending it an edge. Such a
block exists by connectivity of the node. All edges between the
augmented parts still point forward and each part is connected.
Write t for i's cutoff, p for its clock row and q for the trigger
key. Here t is positive by (1).

The decoder will have the augmented parts and the trigger headers.
In augmented block i mark every column touching p with ID > q.
Use no marks at zero. We claim

* no original internal column is marked,
* every attached U contains at least one mark.

Indeed any internal neighbour of p was released by t and, by fact
3, no earlier. Its packet key is at most q, so its ID is at most q.

For U, every external row touching U is in a block through i
and has position at most t by (1). Thus at t the late-row
component of any column of U stays in U. It has at most k columns.
Take a column y receiving a crossing edge from i. Its packet came
strictly after i closed but was released by t. It must therefore
have been released exactly at t, with key greater than q. Its
entire packet lies in U. The neighbour attaining its key gives
the mark, possibly at a different column from y.

A mark need not identify the other columns by adjacency alone.
Use one global partition into **atoms** consisting of the final
leaf components and singleton trigger columns at every depth.
Every attached U is a whole leaf since k ≤ B. Each augmented
part is a union of atoms, so remove exactly the atoms containing
marks and restore each as a separate terminal component.

Why can we send the atoms in O(n) bits? They admit an order in
which all arcs between atoms go forward. Refine each block by
its child components followed by its trigger singletons. There
are no edges between distinct children of that block, and the
triggers are sinks. Recurse. Take one spanning tree per atom
and send the degrees of their union in unary. Any forest with
those degrees in the graph gives exactly the same partition.
Across each true prefix of atoms the row degree sum minus the
column degree sum is zero. All crossings point out, so none can
be used. The edge count then forces connectivity in every atom.
This argument uses the order only in the proof.

## 4. Encoding the augmented hierarchy

Here are details because a packet can join many earlier components.
Use the [local endpoint decoder](../general/TERMINAL_DATES.md)
on the augmented parts. Each node returns a forest with one tree
per augmented part, or a tree on the entire node at a leaf.

At a parent complete each child's returned forest to a tree using
edges inside the child. For a nonleaf child v with b closed blocks
and u unattached terminal components this adds b+u−1 edges. Record
both endpoints of up to max(0,b−1) such edges by local ID in v.
For the remaining at most u edges, record v's depth at both
endpoints in a global table of dates per label.

In a closed block join the completed child trees and the trigger
columns to a tree. After shrinking the child trees there are r
child vertices and j ≤ k trigger columns. Every joining edge goes
between a child and a trigger, and there are r+j−1 edges. Send
**only the child ends** of these edges. One local ID per child
is enough except for j−1 further occurrences. Trigger ends are
discarded before descent. Finally attach each small terminal tree
by one edge from its assigned block, using a fixed public choice
given the two original parts. This completes the construction.

Send the root forest degrees and the date list lengths in unary,
and the local fields in preorder. At each node include the ordered
trigger packets, their clock rows (or zero) and keys. To decode,
use the degree argument from Section 3 to find the augmented parts.
The triggers identify the closed parts and their order. Recover
the attached atoms by the mark test and subtract the two endpoints
of each public attachment edge. Now remove triggers and identify
the actual children. For each child restrict the resulting degrees
to it, subtract the separately recorded local occurrences and
the occurrences on those labels dated at that child's depth.
The result is exactly its returned forest degrees. Different nodes
at the same depth have disjoint label sets. This reconstruction
never guesses a pairing of the original endpoints.

### Bit budget

* For C large enough, L at least halves on descent between nonleaves.
  If L ≥ k, child size is at most L⁴. If L < k, the child has
  size below B. Two steps either reach a leaf or
  reduce size to at most log₂ m, since (4 log₂ L + 1)⁴ is
  smaller than L−1 for large L. Thus depth is O(H).
* The ordered headers and local fields cost O((1+bk)L) per
  nonleaf, including counts. Indeed each child names the local
  IDs on itself, including its attachment to a parent trigger
  if applicable. Excess parent attachments can be charged to
  the parent, at most k per closed block. At leaves the first
  local ID and count overhead total O(n) since log₂(2m) = O(m)
  and the leaves are disjoint. As b ≤ m/(k L³), the nonleaf
  bill is O(m/L²), summing to O(n) by geometric growth of L
  backwards along each path.
* The forests only grow. Summing degree and date-count headers
  takes O(n) bits. Unattached terminal children have size > k.
  Their number over the entire hierarchy is O(n/k), by charging
  each member the reciprocal of its child size. Sizes at least
  halve along a path. Each date costs O(log₂(2H)) = O(k) bits.

This proves the linear description, including the atom preamble.

## 5. Turn the description into lists

At a split make one list using the following integer stamps.
Do not include a label if no rule assigns it a stamp.

* Include each row sending a crossing, with its closed block
  number. Also include each row touching its own trigger and
  some column outside that trigger packet, with its block number.
* Give each trigger column its own block number. For other
  columns receiving crossings use the greatest sending block
  number.

Sort by stamp, rows first on ties. An included row is no later
than its cutoff by (1) or fact 2. Every included column is later
than its stamp's cutoff by (1) or fact 1. Monotone cutoffs prove
truth for **all** forward pairs. This covers all crossing edges.

A row adjacent to a trigger column in its block but omitted
from the list has neighbours only in that trigger packet.
For each trigger column make one extra list of its omitted
neighbours followed by itself. These are true edges. Each such
row now becomes isolated and needs at most k such occurrences
over the whole hierarchy. Trigger columns are removed just once.
Earlier blocks' edges into triggers were already covered.

All remaining edges pass to children. At a leaf make one list
per column with all its neighbours followed by it. The leaf
costs at most B occurrences per label, and B = O(H) since
(log₂(8H)+1)⁶ = O(H). Together with O(H) levels of the main
lists, this proves the claimed per-label bound.

## Limits and checks

The code uses a fixed oriented graph. In particular it does not
count every tree allowed by the public optimisation search, which
may change basis after a split. Nor are the list supports public
before the menu entry is known. The [public support algorithm](ONLINE_MERGE.md#if-the-supports-themselves-are-public)
does not directly apply. An unrestricted linear comparison bound
remains open.

[PacketClocks.lean](../../LinearMatroid/PacketClocks.lean) proves
the first-release and clock facts, the crossing inequality and
both marker implications. The recursive code, list construction
and asymptotic bounds are written proofs. The
[local check](../../scripts/check_packet_clocks.py) exhausts small
bipartite graphs, thresholds and caps. The [recursive check](../../scripts/check_packet_lists.py)
reconstructs the hierarchy from degrees, dates and headers and
tests the lists including nonedges. Both use small parameters to
exercise several levels.
