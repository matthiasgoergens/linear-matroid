# Only terminal components need depth fields

[Changing the packet basis](PACKET_DATES.md) can encode Ω(n log₂ H) bits in the splits alone on simple graphs. A joint code pays only for the mask changes beyond linear cost.

[Pricing only crossings](TERMINAL_STARS.md) removes the date charge
for one-outsider components under a different scheduling rule and
shows why using more triggers can help.

The [future tree algorithm](FUTURE_TREES.md) describes a hierarchy
of matroid splits. Its current worst-case comparison rate is
O(H log₂(2H)), where H = 1 + log* n. Can the description be made
linear? There is a sharp distinction between the two kinds of
children. **A child made by deleting a trigger needs no depth
field.** But the dates at which terminal components separate can
really carry Θ(n log₂ H) bits, even on simple graphic examples.

Here terminal means a component of the remainder after all closed
blocks at one node. It can itself have a large subtree. A leaf
instead means the recursion has reached its size cutoff.

## A smaller code

Use precisely the legal trees of [future splits](FUTURE_TREES.md#1-the-unweighted-menu).
At a nonleaf of size m put L = ceil(log₂ m) and a = L³.
There are b ordered closed blocks of size greater than a and t
terminal components. Each closed block is connected in its ordered
slice. Deleting its one rank-preserving trigger leaves components
of size at most a. These components and the terminal components,
also of size at most a, are the children.

Let T be the sum of t over **nonroot nonleaves**. There is an
injective description of length

    O(n) + 2 T ceil(log₂(4H+1)).

So a large number of children at a split is harmless by itself.
Even a single trigger creating a million children can be handled
without a single date for those attachments. This refines the tree
count. The comparison algorithm also charges for probing the rows,
so reducing this code alone would not prove a linear bound.

**Encode bottom up.** As in the original proof send one lifted basis
G. At it all node graphs are induced, exchanges go weakly forward
between parts and distinct terminal components are nonadjacent.
All children are connected. Return from each nonleaf v a forest
F_v spanning each of its b+t parts separately. A leaf returns a
spanning tree if it is a child. A root leaf needs no description.

At the parent, first complete each child's returned forest to a
single tree using edges inside the child. A nonleaf child v needs
exactly b+t−1 extra edges. Then join each child of a closed block
to its trigger by **one** edge. Such an edge exists by connectivity
since deleting the trigger separates the children. No such edge
is needed for a terminal child. This constructs the parent's forest
without replacing any edges.

For each nonroot v record the endpoint occurrences **on v** added
in these two operations.

* Record the endpoint of the attachment to the parent's trigger,
  if any, by its local ID in v. The other end is outside v.
* At a nonleaf record both endpoints of up to max(0,b−1) of the
  completing edges by local IDs in v. There are at most t more
  completing edges. For each remaining edge record the depth of
  v at **both** endpoints in a global table indexed by label.
  These are the only dates.

Send the degrees of the root forest and the lengths of the global
date lists in unary. The total is O(n) since no edge is replaced
and the final forest has fewer than n edges. Send the ordered
trigger lists and local fields top down. Counts and local IDs
cost O((1+b)L) per nonleaf. Since b ≤ m/L³ and L³ ≤ m at
nonleaves, this is O(m/L²). Its sum is O(n) by charging each
label on its path, on which L at least halves with the fixed
large cutoff. Each leaf costs constant bits for its local ID.

**Decode top down.** Given a node's forest degrees, enumerate any
forest on its induced graph with those degrees. Its components
give exactly the parts by the [degree lemma](../../LinearMatroid/SealForest.lean).
Indeed across every true prefix all crossing edges point forward,
so matching the zero net flow forbids crossings. The edge count
then forces connectivity in each part. Trigger IDs identify and
order the closed blocks. Deleting their triggers reveals the
children with their actual label sets. No forest edge pairing
has to agree with the encoder's choice.

To pass degrees to a child v, restrict the parent's degree vector
to v and subtract the local occurrences and the occurrences dated
at v's depth on its labels. The result is exactly the degree vector
of F_v. The decoder now knows the local ID alphabet, and distinct
nodes at that depth have disjoint labels. This is why attaching a
child to a trigger need not cost a date. For the local fields one
may always send their count before the IDs. This also avoids any
need to know a child's split before reading its degrees.

## Independently selectable dates on a simple graph

We give a matching worst-case count and a stronger statement about
choosing the tree in hindsight. Use the true greedy basis throughout.
At each closed block permit **any** cutoff with both properties

1. every winner in the block precedes or meets the cutoff,
2. every outsider receiving a crossing exchange from the block
   lies strictly after the cutoff.

The canonical closing algorithm satisfies these with the trigger
position. Here we allow a later internal outsider and need not put
the cutoff at any trigger. Call a legal tree with these properties
at all nodes a priced tree. The true basis must lift through the
tree, with the designated triggers outside it.

For arbitrarily large n there is a simple connected graph with n
edges and a family of strict orders with the same optimal spanning
tree for which **any** choice of priced trees needs Ω(n log₂ H)
bits, even on average under the uniform family. In particular the
unweighted legal tree count in the original potential cannot be
bounded by 2^O(n).

### Graph

Start with a path of q edges, for a sufficiently large fixed q.
At each edge uv add a private vertex w and edges uw, vw. Call
these last two edges a pair. Take the path and each uw in the
displayed spanning tree. The outsider vw has just two exchange
neighbours, uw and uv. There are s₀ = 3q edges.

To build level j ≥ 1, put 2^(s_{j−1}) disjoint copies of the
previous construction in series, identifying just consecutive
path endpoints. Prepend two new path edges, a stub and a clock.
Add two chords, one over the entire new path, one over the whole
path except the stub. Their fundamental supports are exactly
the indicated paths. They are distinct from all existing edges.
Thus sⱼ = 2^(s_{j−1}) s_{j−1} + 4. Include the two new path edges
in the displayed tree. Stop at height h. The number N of pairs
is Θ(n) since the number of internal nodes is at most the number
of bottom copies. Also h = Θ(log* n), by bounding each size increase
between one and two exponentiations.

Each pair chooses independently one of the h internal ancestors
of its bottom copy. Put all bottom path edges first. Visit internal
nodes in postorder. At each list its stub and clock, its full and
shorter chords in that order, then the pairs assigned to it in ID
order with uw before vw. All fundamental exchanges point forward,
so the displayed tree is always optimal. Every node's child chords
come before its clock. A pair assigned to that node or an ancestor
comes after both its chords. A pair assigned strictly below it comes
before its clock.

### Why the date is forced

At the top, and inductively at a visited internal node of level j,
the instance contains its full path and chords, all descendant
paths and chords, and the pairs still present. Its size m lies
between sⱼ/3 and sⱼ by counting path edges. Hence

    s_{j−1} ≤ ceil(log₂ m)³ < (number of path edges) − 1

for q sufficiently large. Removing both current chords leaves
components of size at most s_{j−1} in the induced exchange graph.
Each chord alone touches more than the cap in path edges.

Consequently a closed block is necessary and the first one must
contain a current chord. Every path neighbour of this chord must
be in that first block since exchanges point forward. It cannot
contain both chords, since deleting any one outsider would still
leave a component over the cap. Its trigger must be the chord it
contains, for the same reason. The other chord is external and
has the clock as a neighbour. Thus the block's cutoff lies
at or after the clock and strictly before the external chord.

Every descendant chord is internal, since it touches a path edge
in the block and is earlier than the clock. For a remaining pair,
if vw precedes the clock then it must be internal by its neighbour
uv and the crossing test. Its winner uw follows it into the block
by the forward orientation. If uw comes after both chords then
it cannot be internal by the winner test, and vw cannot be internal
without it. The pair then forms a terminal component since uv
is already removed. The remaining chord touches at most the stub
outside the block, so no second large block is possible.

After trigger deletion each internal child construction is a
whole component with exactly the retained pairs there, by its full
chord and the disjoint path supports of the children. Extra stub
or clock components do not affect the recursion. At the bottom
no further decisions are needed for the counting argument.
The canonical process supplies at least one priced tree for each
order. Reading the tree tells us where every pair first stayed
outside the closed block, recovering all h^N assignments.

Even a list of trees allowing an arbitrary δN wrong decoded dates
for fixed 0 ≤ δ < 1 needs at least h^((1−δ)N)/2^N entries, by
choosing the errors and their replacement dates. This concerns
errors in **dates**. No lower bound on optimisation follows, nor
does this cover a rule requiring only crossing winners to precede
the cutoff. In fact one can keep all pairs with their home path
edges at every level in this example under that weaker rule.
Take the full chord as trigger, the shorter chord outside, and
the cutoff immediately after the full chord. No pair winner then
has a crossing. This distinction suggests dropping the requirement
to price winners with no external exchanges.

## Verification

[TerminalDates.lean](../../LinearMatroid/TerminalDates.lean)
checks the local budget, cancellation of endpoint multisets, the
forest reconstruction implication, and the forced timing and date
uniqueness lemmas. The graph construction, code assembly and
asymptotic analysis are written proofs. The [small audit](../../scripts/check_future_trees.py)
also runs the [new decoder](../../scripts/terminal_codec.py) with
reduced caps on every enumerated tree and lifted basis.
