# What a change of basis costs in the packet hierarchy

[Packet clocks](../prices/PACKET_CLOCKS.md) encode a whole hierarchy
on one fundamental graph in O(n) bits. Can we use just the resulting
splits as the unweighted menu of [future trees](FUTURE_TREES.md),
forgetting the graph? The recursion in that menu chooses a fresh
witness independently in each child.

**There is a sharp difference.** Write H = 1 + log* n. Count a tree
by its ordered closed blocks, trigger sets and recursive children.
At each node allow any local basis and any order making it optimal.
Let J count membership bit changes from the parent's witness
restricted to a child to that child's witness, summed over the tree.
A trigger removed from the ground set is not a change.

* Such trees with at most J changes admit a description of length
  O(n + J log₂(2+nH/J)), with zero second term at J = 0. There is
  no extra bill for naming the departure dates of small terminals.
* Even on simple connected graphic matroids, the trees alone can
  take Ω(n log₂ H) bits with only one change per label, each change
  on a different label. We can impose J ≤ εn for any fixed ε > 0.
  The constant in the lower bound may depend on ε.
* With no change budget, O(n log₂(2H)) bits always suffice for
  the trees alone, by keeping dates for all terminal components.

The lower bound holds with **one column per actual closing trigger**.
It isolates a problem with counting continuations. A single order
optimised correctly on all the nested faces would keep the original
basis, and the algorithm need not be able to realise every tree.
There is no lower bound here on finding the optimum.

## Counting with two different graphs

Use the caps and leaves of packet clocks. Recall the operation at a
node. Orient fundamental exchanges from rows (basis) to columns.
Remove rows in increasing price order for the clock calculation
only. A column is released the first time its remaining component
has at most k columns. Those columns are one packet. At positive
time its key is the largest ID of a packet column adjacent to the
row just removed. In a separate scan start with all rows present,
insert packets by (time,key), and close and remove a component as
soon as its size exceeds the cap. Its last packet is the trigger.
Delete triggers in the closed slices and take components. Also take
the final components. Recurse on all these children.

At a node the local basis saturates every prefix of the blocks,
and omits every trigger. Thus its restrictions are child bases.
Conversely arbitrary child bases unite to a basis on the same
face. Throughout the hierarchy choose one **lifted basis** F by
uniting leaf bases. Use the induced fundamental graph at F for
the forest code, even when a different local basis G gave the split.
For any such saturated basis the graph inside a slice is exactly
the fundamental graph of that slice, by contracting the basis
outside it. Adjacency components are intrinsic to the slice.

As in the [attachment rule](../prices/PACKET_CLOCKS.md#3-recover-every-small-terminal-without-its-date),
attach each terminal component of size at most k to the last closed
block sending it an edge **at G**. It becomes a whole leaf. After
this move the augmented prefixes are still saturated at G, and the
augmented pieces are connected at G. They have exactly the same
number of basis labels at F, since each original piece has the
same count. So their prefixes are saturated at F too, and their
induced graphs there are connected. Inside each augmented piece
there are no edges between distinct attached leaves at F, since
they were separate terminal components. Each therefore has an edge
to the original closed block at F. Use a canonical such edge.

Send F and the initial witness mask, and a tape of the changed
positions in the traversal's child visits. The tape uses ordinal
positions in the public decoding order, so it can be read before
future child identities are known. Pad to O(nH) visits and send the
subset by index with its size. The binomial bound gives the claimed
change cost. At each node the decoder knows G before decoding that
node's split.

Use the [augmented forest code](../prices/PACKET_CLOCKS.md#4-encoding-the-augmented-hierarchy)
entirely at F. To spell out the interface, the atom forest degrees
first recover the leaf and singleton trigger partition. At a node
the current forest degrees recover connected augmented parts by
zero flow across every prefix. Now switch to G **only to read the
marks** in those parts. For each positive clock row mark its
neighbouring columns in its augmented block with ID above the
trigger key. The marked atoms are exactly the attached leaves by
the packet lemma at G. Return to F to subtract the canonical
attachment edges, remove triggers, find children and propagate
degrees. The clock rows and keys fit the ordinary trigger headers.
No claim of invariant fundamental adjacency between F and G is
needed.

All other charges are unchanged. Only terminals larger than k need
dates, at most O(n/k) of them for k = ⌈log₂(8H)⌉. Endpoints joining
children to triggers are local fields, since the trigger ends are
discarded before descent. Without a change budget simply omit the
augmentation and send all terminal dates in the same forest code.
There are O(n) forest edges with two O(log₂(2H))-bit dates apiece.
This last variant needs F alone.

## A graphic construction with many trees

Use h levels of choices. Think of a rooted tree of groups. A node
with j levels left contains gⱼ child groups. Each group has a
clock edge p leading down from the node to that group's root.
Include one extra edge above the root. A bottom group contains q
cells. All paths below start at the top of the extra edge.

Here is a simple graph, also described by binary supports in a
spanning tree. Use the clock edges, the extra edge and all private
path edges as the spanning tree.

* In a bottom cell extend the root of its group by a private path
  of length r ≥ 2, with first edge a and remaining edges Z. Add
  an edge y across this private path and an edge b from the top
  of the extra edge to its far end. With addition over the binary
  field their vectors are

      y = a + sum Z,       b = y + sum of path clocks,

  including the extra edge in the second sum.
* At the lower end of each group clock p extend a private filler
  path of length fⱼ ≥ 1. Add a chord Q from the upper end of p to
  the filler tip. Its vector is p plus the filler path.

All private vertices are distinct. No chord duplicates an edge.
The fundamental graph is connected since every cell reaches the
extra edge via b, and every clock has a descendant cell. Order
public IDs with all a,b below every Q, and all Q below every y.

Assign each cell one of the h visited levels as its date. In every
bottom group assign exactly q/h cells to each level. Use h dividing q.
At each visited node, take the surviving tree rows except that from
its date onwards a cell uses b in place of a. This is a basis since
each private a coordinate occurs in exactly its own selected cell
row. At a node, visit every row before the columns, with the current
group clocks last among rows, in group order. These are legitimate
local optimum witnesses. After the h specified levels extend the
tree using the restricted basis with no further changes.

## Checking one level

A visited node has at least one and at most h inherited clock rows,
common to all its paths. The root starts with the extra edge. For a
cell let P be the sum of inherited and descending clocks on its
remaining path. Its unselected switch column (a or b) always has
support consisting of the selected row, Z and P. Its y, when present,
has support

    a and Z             before the date,
    b and P             at the date.

After that split y is gone. In particular the unselected switch
still touches every path clock after the date.

Consider a current group clock p. More than k switch columns touch
it. Until its clock time all its neighbours are in one component
with more than k columns. At that time every such neighbour becomes
a singleton in the clock calculation, since none touches a later
current group clock. These neighbours are exactly its switches,
its own Q, and the y's due now. All other columns apart from the
other groups' analogous neighbours release before the current
clocks. Indeed their entire supports consist of earlier rows.

In the insertion scan, the early columns are only private y's and
descendant filler chords. They form small pieces within their own
groups. The switches of a group now arrive before Q, connecting
every private path, every descending clock and its attached filler,
and the current clock. The first group also takes the inherited
clocks. All other groups have lost those rows on removal of the
first block. No early column joins two groups. The sizes below
ensure the component stays within the cap until Q arrives. Then
Q brings in its private filler and the block closes. Every due y
arrives later with all its rows removed, becoming a terminal singleton.

Deleting Q from the block leaves isolated filler rows and one
connected core. The core has precisely the claimed form for descent.
The first group retains the inherited clocks and its own p. Every
other group retains just its p as the new common clock. In fact
contracting external basis rows just drops the corresponding
coordinates of each fundamental support. In the child one can
switch a to b by the same binary identity, since the private a
coordinate still occurs once. This proves the induction even for
a path that repeatedly visits the first group.

## Fitting the actual logarithmic caps

Here are details to avoid relying on tunable caps. Let h run through
3 times powers of two, q = h¹², and temporarily set k = ⌈log₂(8h)⌉.
Take fixed r. Let Mⱼ count a node's labels excluding inherited clocks
at the start of a visit with j dates left. Put M₀ = (r+1)q.
Let Nⱼ₋₁ be the cell count in one group, with N₀ = q. Compute
bottom up. For one group put

    s = 1 + Mⱼ₋₁,
    L = least integer with k L³ ≥ s+h,
    fⱼ = k L³ − s + 1,
    w = s + Nⱼ₋₁/h + fⱼ + 1,
    gⱼ = floor(2^L / w) − 1,     Mⱼ = gⱼ w,     Nⱼ = gⱼ Nⱼ₋₁.

The term Nⱼ₋₁/h counts the y's due at this visit. The core size
without inherited rows is s. Since w = O(s) and L grows at least
as a constant times (s/k)^(1/3), for large h

    2^(L−1) < Mⱼ ≤ Mⱼ+h ≤ 2^L.

Thus every actual node here uses the intended logarithm L and cap
k L³. Before Q the component has size at most s+h. With Q and its
filler it exceeds the cap even without inherited rows. Early pieces
are smaller still. All these nodes exceed the cutoff C k⁶.

For total size, the excess fⱼ is O(h + k^(1/3) s^(2/3)) by
minimality of L. Thus (fⱼ+2)/Mⱼ₋₁ = O(1/h²) uniformly, since
Mⱼ₋₁ ≥ q. The ratio Mⱼ/Nⱼ is obtained by adding 1/h to the
previous ratio and increasing the previous ratio by at most a
factor 1+O(1/h²). Hence n = Mₕ+1 = Θ(r Nₕ).

Finally H = 1+log* n = h + O(log* h). For the upper bound each
step increases log* by at most one since L ≤ Mⱼ₋₁. For the lower
bound start T₀ = h and Tⱼ = 2^Tⱼ₋₁. Inductively Mⱼ ≥ Tⱼ⁶,
since Mⱼ₋₁ ≥ Tⱼ₋₁⁶ implies L−1 ≥ 6Tⱼ₋₁ for large h.
The chosen h stay a constant factor away from the next power
of two, so k really is ⌈log₂(8H)⌉.

## Counting

Read the date of y from the split where it becomes terminal. Even
without the witnesses this gives at least

    (q! / ((q/h)!)^h)^(Nₕ/q)

different trees. The log is Ω(Nₕ log h), since q! ≥ (q/e)^q and
(q/h)! ≤ (q/h)^(q/h). We can even fix the root witness by prescribing the first q/h
departures in every bottom group. This removes at most q bits per
bottom group. All participating cells end in the b state. The
bottom cores have the same labels and supports regardless of the
intermediate dates, since all y's have left and the first group
always inherits the earlier clocks. Choose the same continuation
there. Thus even the initial and final masks together need not
distinguish the trees.

Only a and b switch, once per cell at most.
Taking r large enough gives 2Nₕ ≤ εn. For a sharper interpolation
at fixed r, allow dates on just a fixed subset of the cells, making
the rest permanent a cells with y always internal. Replace Nⱼ₋₁/h
in the sizes by the participating count per group divided by h and
include the permanent y's in M₀. With l participants per bottom
group divisible by h, this gives Ω((l/q)n log H) bits of tree
choices for at most 2(l/q)Nₕ bit changes.

Consequently the linear-bit threshold J = O(n/log₂(2H)) from the
upper bound cannot be increased by a growing factor in this model.
Counting all local witnesses separately would miss the distinction
between mask information and tree information. Here the **splits
themselves** record the choices.

## Checks

[Lean](../../LinearMatroid/PacketDates.lean) verifies the clock
release test for a large star, the earlier release test, binary
coordinate identities, cap inequalities and one-change accounting.
The graph construction, counting and tree encoding are written proofs.
[Reduced-cap tests](../../scripts/check_packet_dates.py) recompute
fundamental supports by binary elimination, release packets, close
blocks and project onto the child rows. They use r = 2 and small
regular trees to exercise the induction, independently of the
asymptotic size calculation.
