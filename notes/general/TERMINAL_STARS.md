# Price only winners with crossing exchanges

[Packet clocks](../prices/PACKET_CLOCKS.md) remove the dates of all
small terminal components by closing on groups of outsiders.

[Terminal dates](TERMINAL_DATES.md) showed why describing a split
tree can take Θ(n log₂ H) bits, H = 1 + log* n. That example made
a winner obey a cutoff even when it had no external competitor.
Here we drop that requirement. There are three consequences.

* A different insertion order removes the date charge for every
  terminal component with one outsider, including a singleton.
* Two outsiders per component can still force the full charge
  for this particular insertion order.
* Even with arbitrary insertion orders and cutoffs, allowing
  only a small fraction of the possible triggers at each node
  can cost Θ(n log₂ H) bits.
  On the same family one tree works for every input if allowed
  more triggers.

These are structural results. The upper bound describes a hierarchy
at a **common basis**. The [future tree predictor](FUTURE_TREES.md)
also counts legal continuations with changing local witnesses.
We do not have the same bound for that larger menu.

## Schedule by winners

Use the legal splits and caps of the previous note. Fix the actual
minimum basis G. At each node work in its induced bipartite graph
of feasible exchanges x → y, with winner x and outsider y. A cutoff
at a closed block is valid if for every edge from that block to
another, x is at or before the cutoff and y is strictly after it.
The cutoffs must be nondecreasing. We work with positions in the
true strict order, not arithmetic combinations of weights.

Call a winner active if its degree **at the start of this node**
is at least two. For each outsider y set

    t(y) = maximum position of an active neighbour, default 0.

Insert outsiders by increasing (t(y), public ID). Start with all
winners present. As usual remove a component the moment its size
exceeds the cap. Give it cutoff t(z) for its triggering outsider z.
The remainder gives terminal components. Recompute the times at
the next node. This is a hidden witness construction. No algorithm
is given G or the positions.

The usual rank and size conditions hold for any insertion order.
For a crossing x → y, winner x has an internal neighbour u by
connectivity. Thus x is active. Its block closed before y arrived,
since otherwise x and y would have joined. We get

    position(x) ≤ t(u) ≤ t(z) ≤ t(y) < position(y).

A zero clock cannot have an outgoing crossing. Prices can coincide.
In particular the new times are legitimate for the comparison
inequalities even when an internal outsider is very late.

## Recovering a star without a date

A terminal component with one outsider y consists of y and all
its degree-one winner neighbours. Indeed a terminal winner cannot
have any edge to a closed outsider. Any other neighbours of y
are active and in closed blocks. Call this component a star,
allowing no private winners. If it has no incoming edge it is an
entire connected component of the node graph. Leave it alone.
At a connected nonleaf such a component cannot be terminal, as
the node size exceeds its cap. The root needs no dates anyway.

**For encoding only**, attach each remaining terminal star to the
last closed block i sending it an edge. The augmented blocks are
connected, and all edges still point weakly forward, since this
star has no outgoing edges. Unattached terminal parts are mutually
nonadjacent. Send the ordered triggers and for each trigger z the
identity of the winner at t(z), or zero. This adds O(n) bits by
the same sum of local header budgets as in terminal dates.

Given the augmented parts, consider an outsider y other than z
inside augmented block i. With p the reported clock winner for i,
the exact test for a temporarily attached outsider is

    p exists, p → y is an edge, and ID(y) > ID(z).             (1)

Indeed if attached, all active neighbours are in blocks through
i. Each had an internal neighbour when its block closed, so their
positions are at most t(z). Since y was inserted after z, equality
t(y)=t(z) follows and the tie went to z. The incoming edge makes
the clock positive. Conversely the test implies t(y) ≥ t(z), so
y entered after z and cannot be internal. This includes the case
that p itself lies in an earlier block that closed at the same time.
Remove each identified star with its private winners.

**Forest accounting.** Use the previous [local endpoint code](TERMINAL_DATES.md#a-smaller-code)
on the augmented parts. At a node first build the unaugmented
part trees from completed child trees and trigger attachments.
Attach each star tree by one fixed edge from its assigned block,
say from the least-ID possible winner there. This gives a forest
spanning exactly the augmented parts. Its degrees recover those
parts by the zero-flow argument. After (1), undo these fixed edges
by subtracting a degree at each end. Exactly the original child
labels and the unaugmented forest degrees are now available to
the local decoder. It does not need to recover any other actual
edge of the encoded forest.

For a nonroot nonleaf with b triggers and u terminal components
containing at least two outsiders, the parent must complete only
b+u pieces. An isolated terminal winner would be an isolated vertex
of this connected node. Thus with U the sum of u over such nodes,
the description length is

    O(n) + 2 U ceil(log₂(4H+1)).

All endpoints still have linear total multiplicity. In particular
if U = O(n/log₂(2H)) the whole hierarchy has a linear description.
The date saving applies to any fixed G common to all local splits,
even if their witnessing orders differ. One root mask gives G.

## Sharpness for this scheduling rule

Modify the [simple path construction](TERMINAL_DATES.md#graph).
For each private vertex w use two consecutive home path edges
uv, vr dedicated to it. Add winner uw and outsiders wv, wr. Now
w's winner has degree two. Add a full chord across the bottom
path so that all home path edges are active even at an endpoint.
Use a sufficiently large fixed bottom path and the same tower
of copies, stubs, clocks and chord pairs as before, with sizes
recomputed. When there are two current chords give the full chord
the smaller ID. Put bottom path edges first, then bottom chords,
then visit internal nodes in postorder as before. At the chosen
ancestor place uw after its two chords, then wv and wr.

At a visited internal node both current chords have virtual time
equal to the clock position, since the clock is their common
latest active neighbour. Every descendant chord has earlier time.
Before the full chord arrives each component fits the cap since
it lies in one lower copy or is a singleton. The full chord closes
the entire path with the earlier triples. At this call each private
winner uw still present has both neighbours, so its two outsiders
have time equal to its position. A triple assigned to this node
therefore stays outside and forms a terminal component with two
outsiders. Earlier triples go down to their homes. As before the
tree recovers one independent choice among h levels per triple,
and there are Θ(n) triples with h = Θ(H). This lower bound is for
the specified scheduling rule. Other rules can move both private
outsiders to the beginning together.

## Why minimising the number of triggers can also fail

Here is a different family. It allows **any** crossing-valid
cutoffs, and even a choice of the entire tree in hindsight, subject
to using the fewest possible closed blocks at every node. The
dates are forced by filling each child exactly to capacity.

### Set the sizes from the bottom up

Fix height h large. Write sⱼ for the desired size on entry to
level j after all higher exits. Choose L₀ = h² and s₀ = L₀³.
Take a bottom path of s₀−1 edges with a full chord. On
N₀ = h floor((s₀−1)/h) of these edges uv put a private pair
uw, vw as in the original construction. The path and uw are
winners. In each group of h pairs assign the h exit levels 1,...,h
by an arbitrary permutation. Thus s₀ counts just the path and
chord. All pairs have left by then.

Inductively choose the largest integer Lⱼ with Lⱼ³ ≤ 2^(L_{j−1})
and put sⱼ = Lⱼ³. For large h this gives

    ceil(log₂ sⱼ) = L_{j−1},      cap(sⱼ) = s_{j−1}.

Each child still has N_{j−1}/h pairs due to leave at level j in
addition to its s_{j−1} retained labels. Put

    dⱼ = s_{j−1} + 2N_{j−1}/h,
    Bⱼ = floor((sⱼ−4)/dⱼ),       Nⱼ = Bⱼ N_{j−1}.

Join Bⱼ copies in series. Prepend the stub, clock and enough
extra path edges to use the remainder sⱼ−4−Bⱼ dⱼ. Add the full
and shorter chords as before, skipping only the stub in the latter.
Place all path edges other than clocks first. Then list bottom
chords, and at each higher node in postorder list its clock, the
two chords and its exiting pairs, private winner before outsider.
The spanning tree clearly wins throughout.

Here Nⱼ counts all original pairs in a subtree, including those
already gone. We have sⱼ/Nⱼ = s_{j−1}/N_{j−1} + 2/h plus a padding
term at most (4+dⱼ)/Nⱼ. These terms sum to O(1), since Bⱼ ≥ 2^h
throughout and the previous ratio grows by a factor at most
1+5/Bⱼ apart from the 2/h increment (use dⱼ ≥ 1).
Thus Nₕ = Θ(n) for n=sₕ. Also h = Θ(log* n) by the size recursion.

### One closed block forces the dates

At an intact node one closed block suffices. Take the full chord,
all the path edges, all descendants and precisely the pairs due
to stay. Use the full chord as trigger and its position as cutoff.
The shorter chord and the exiting pairs remain outside. Deleting
the trigger leaves the prescribed children of size exactly the
cap plus isolated path edges. A connected node over the cap cannot
use zero blocks.

In **any** one-block solution one current chord must be in that
block. Otherwise the block is confined to a child copy, leaving
the current chords with more than the cap in other path neighbours
in the remainder. Only one current chord can be internal, and that
chord is the trigger, since either alone spans more path edges
than the cap. Every child path edge must be in the block. The
clock winner has an edge to the external chord, so even the weak
price rule puts the cutoff at or after the clock. Every descendant
chord and every pair due to stay has its outsider before that clock
and a neighbour on the child path. Each is forced inside by the
crossing condition and forward orientation.

Those forced labels already form a connected set of size exactly
the cap in each child after trigger deletion. Even one extra pair
would enlarge it, which is illegal. Thus the omitted pairs are
exactly the ones due to leave, and induction recovers all the
assignments. The number of trees needed is at least
(h!)^(Nₕ/h) = 2^Ω(n log₂ H).

### How many extra triggers are needed?

The same lower bound holds if at every intact level-j node the
number of closed blocks can be as large as 1 + Bⱼ/(4h). Indeed
the first closed block using either current chord must still
exist. Each earlier block, being connected with no current chord,
touches at most one child copy. Without any current chord in
a closed block, all untouched copies would still be linked in
the terminal slice by the full chord, exceeding the cap.

At the first block using a current chord, the clock and both
chords are still present. The clock has no other neighbour and
could not have been in an earlier large connected block. The
untouched path edges alone outnumber the cap. As before exactly
one current chord lies in this block, it must trigger, and the
clock forces the cutoff. The saturation argument works verbatim
in every untouched child. In particular none of its pairs due
to leave can be inside, and its full prescribed child is a
component after trigger deletion. Anything done later in this
split cannot change that child.

To count, mark a child copy spoiled if an earlier block touched
it. Give up on every group of h pairs in that copy. The tree
itself reveals these copies by the labels in its blocks. Each
spoiled copy at this node costs one earlier trigger and accounts
for a 1/Bⱼ fraction of its original groups. At most 1/(4h) of
the original groups are newly spoiled per level. Thus a given
tree decodes at least three quarters of all groups, leaving at
most (h!)^(Nₕ/(4h)) assignments consistent with it. This proves
the same asymptotic lower bound. Equivalently a linear-bit menu
must sometimes spend more than 1 + Bⱼ/(4h) triggers at some
intact node, even though one is locally feasible there.

### Spend more triggers and use one tree

Move all private pairs to the start of the outsider scan, inserting
their outsiders before any chords. Put the chords in their true
relative order. Keep this same order on all recursive restrictions.
The initial pair stars on distinct path edges have size three and
never trigger. They stay with their home edges when a block closes
and through deletion of a chord trigger. Consequently no private
edge ever crosses. All actual crossings are path winner to chord.
Every path winner of a closed block with an outgoing crossing has
an internal chord neighbour or only a private neighbour. In the
latter case it could not belong to a large connected block, since
the private pair has no further neighbours. Thus its internal
chord occurs at or before the trigger, and the crossing chord
occurs later. The trigger position is a valid cutoff.

This one tree works for every permutation choice. In fact at the
root, each child copy before its own first closure has more than
the cap once both its chords have arrived, including the extra
pairs. No current chord has yet arrived, so the scan creates at
least Bₕ closed blocks there. Keeping the number of triggers as
small as possible would destroy this freedom.

## Checks

[Lean](../../LinearMatroid/TerminalStars.lean) proves the crossing
inequality, clock test, saturated-set implication and the summation bound on spoiled groups. The
[graph enumeration](../../scripts/check_terminal_stars.py) checks
the local augmented decoder and crossing inequalities for all
labelled 3 by 4 and 4 by 3 bipartite graphs and all nontrivial caps.
The global constructions and counting arguments remain written proofs.
