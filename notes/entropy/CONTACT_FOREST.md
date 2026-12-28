# A short forest certificate removes pair coverage

Choose a hidden sample S of labels, possibly after seeing the
input order Π. Suppose that on every supported order

    Pr[x ∈ S | Π] ≥ 1/h     for every label x.

**No pair coverage is needed.** In the order on S alone choose
a copy layout as in [monotone slots](MONOTONE_SLOTS.md). Different
samples may use completely unrelated packets. Let Z include S,
its partition into packets and their specified internal lists.
Write σ for the assignment to k indices, W for the word of indices,
and R for the sum over packets of log₂(2 + row crossing bound)
as defined there. Put

    D = E_z [log₂(k!) − H(σ | Z=z)],
    B = n + I(Π ; Z) + D + H(W | Z) + E R.

**Theorem (written proof).** For every matroid, an exact tree
has expected comparison cost O(h² B). It uses the prior in its
design. Structural computation is free. This strengthens the
[shared grouping theorem](MASKED_TRANSCRIPT.md) where its mask
covers all pairs. That theorem also allows missing internal pairs
given a full grouping.

For instance arbitrarily interleave a fixed number of streams.
Each can have its own hidden layout, with many copies, and the
streams can depend on one another arbitrarily. Sample one entire
stream uniformly. Linear information and deficit budgets for the
individual streams give linear expected comparisons on their union.
No two labels in different streams are ever sampled together.

The key obstacle is a path query on x after its nearest exchange
partner has been omitted. We construct a sparse graph **on the
sample** which supplies substitute partners. The graph costs only
O(n) bits even though its construction sees the whole order. It
is proof data only.

## 1. An exchange forest in at most 4n bits

Fix the order, using one-based ranks p. Let G be the greedy minimum
basis. On its bipartite exchange graph give edge bx, with b in G,
length p(x)−p(b). These lengths are strictly positive. Choose a
minimum spanning forest F, breaking ties between forests by a fixed
public order. Send G in n bits and the degrees in F in unary with
terminators. The latter cost at most 3n bits. Indeed

    length(F) = Σ_{x outside G} p(x) deg_F(x)
                − Σ_{b in G} p(b) deg_F(b).

Every spanning forest of the graph with those degrees has the
same length. The decoder takes the first such forest, without
knowing p.

At every cutoff L the forest edges of length ≤ L preserve all
components of the graph at that cutoff. Otherwise an edge of
length ≤ L would replace a longer edge on its forest path.
In particular any connected component obtained by our client's
interval cuts and direct sum splits inside a cell of rank span L
lies in **one** such forest component. Indeed the actual optimum
exchange graph restricts by induced subgraphs under these operations,
and its components are the matroid components by
[canonical projection](../structure/HIDDEN_HIERARCHY.md#why-actual-cuts-respect-the-hidden-tree).
The forest path may leave the cell.

## 2. Project to any sample

Use the forest metric given by **sums** of lengths. Within each
tree meeting S assign every vertex to its closest site in S,
breaking ties by ID. Each region is connected. Moving along the
path to the chosen site shortens its distance by the distance
moved, while no competitor can gain more. Send one bit per forest
edge indicating whether its owners differ. The uncut components
with a site recover all ownership, since each contains exactly
one site. Ignore trees without sites. Contract the regions, keeping
a forest on S.

For packet i on S define g_i as the smallest **full rank gap**
on a projected edge leaving i, or n if none. This gap concerns
the two sites. The projected edge need not itself be an exchange.

**Packing lemma.** Suppose a site x in packet i lies in a component
of at least r vertices of F restricted to edges of length at most L.
If g_i > 2rL, at least r vertices belong to regions owned by i.
Hence at most n/r distinct packets can have such a site and gap.

Take the first r vertices of a breadth-first traversal in that
component from x. They are within forest distance rL. On each
path from x to one of them consider an edge uv traversed away
from x. Let a be the distance from x to u and e the edge length.
The respective owner distances are at most a and a+e since x
is available as a site. The rank gap between the owners is at most
their forest distance, hence at most 2(a+e) ≤ 2rL. A first change
from packet i to another packet would contradict g_i. All r vertices
therefore have owners in i. The regions used by different packets
are disjoint.

## 3. The closest projected contacts are affordable

We claim

    E Σ_i log₂(n/g_i) = O(B).                                 (1)

Encode σ given Z. Send W by its conditional code and the forest
data of Sections 1–2. At each packet with a projected edge leaving
it, identify one attaining g_i. In a public list of incident edges
send its index in unary. The total length is O(n) because the
projected graph is a forest. Also send the sign of each offset.
These extra fields are needed because the new graph does not
inherit the original winner/loser orientation.

Use the [red and blue offset argument](../packets/PACKET_SPAN.md#2-charge-one-actual-exchange-per-packet).
Choose a colouring retaining at least a quarter of the total score
on arrows from red packets to blue ones. Mark the retained rows.
Send absolute indices of unmarked packets. Thus the opposite blue
site's position in the **sampled** order is known. Send a short
offset to the red site in sampled ranks. The magnitude is at most
g_i, and the position reached identifies the red index via W.
Using width floor(log₂ n)+1 even when k is small costs O(n)
above log₂(k!) before savings. Comparing the mean length with
H(σ | Z) proves (1). Empty projections use empty tables.

## 4. Sum of last query depths

Run the [stopped client](../packets/HIDDEN_PACKETS.md#1-the-algorithm) on
the full matroid. Write H = floor(log₂(n)/2), N = 2^H, and m
for the number of bits already requested at a level, 0 ≤ m ≤ H.
Let t_i be the number of levels at which at least one site of
packet i is queried. These levels form an initial segment. We show

    E Σ_i t_i = O(B).                                         (2)

We need a simultaneous span estimate, since a packet can touch
many cells. At depth m put a = floor(m/4), l = ceil(n/2^a).
Except with probability O(2^(−m/2)), every cell has rank span
at most 4l. To see this partition the order into aligned runs of
l positions and a possible shorter remainder. A cell of larger
span contains a full run strictly after its first position. The
sample count on that run must be below the cell width 2N/2^m in
shifted counts. Its binomial mean z is at least N/2^a and variance
at most z. For m ≥ 4 the width is at most z/2. Chebyshev and the
union bound over at most 2^a runs give probability at most
4·2^(2a)/N ≤ 4·2^(−m/2). Smaller levels are harmless. Thus all
bad levels together cost O(n) expected packet visits.

On a good level a queried site is in a connected component of
size greater than 2^m. By Section 1 this puts it in a threshold
forest component of size at least r = 2^floor(m/8), with L = 4l.
The packing lemma leaves at most n/r packets excepted. Summed over
levels this is O(n). Every remaining queried packet satisfies

    g_i ≤ 2rL ≤ 32 n 2^(−m/8).

It can pay at most O(1+log₂(n/g_i)) such levels. This proves (2).
All bounds hold for the realised mask and grouping, apart from
the stated expectation over anchor sampling and order.

## 5. Pay for the full transcript

Write C for the sample coins of the client and sorted anchor data,
T for the full stopped paths. The hidden mask is drawn independently
of these coins given Π. Use the [masked transcript lemma](MASKED_TRANSCRIPT.md#1-a-general-information-inequality)
with a requested bit covered precisely when its label is in S.
Send W, all t_i, and the number of sites strictly before each anchor.
The latter costs O(√n log n) bits. As in
[the joint prefix code](MONOTONE_SLOTS.md#2-the-stopped-paths)
send the vector of t_i-bit paths at the assigned index for each
packet. This costs O(B) in expectation by (2) and the crossing
bound. These data answer every covered request given its full
history. Consequently H(T | C) = O(h B).

Let Y be the actual terminal orders, concatenated in public terminal
order, and Y_S their restrictions to S. Conditional on C,T,Z,
the [short index prefixes](MONOTONE_SLOTS.md#3-sorting-the-terminals-using-short-prefixes)
give

    H(Y_S | C,T,Z) = O(B + H(T | C)).

Indeed the query graph consists of cliques on sites in each
terminal. At packet i its cross-packet degree is at most b_i
times the largest size of any terminal it touches. That size is
at most 2^t_i except at the cap, where log₂ n ≤ 2t_i. Hence the
sum of logarithmic degrees is O(n + Σ t_i). To charge the lengths
of the prefixes, the code for σ includes the **full** T at expected
cost H(T | C), the sorted anchors, W, and the prefix witnesses
as in [the projection proof](MASKED_TRANSCRIPT.md#4-recover-the-paths-then-the-terminal-graph).
This is why the paths are handled first.

For the final use of masking, list the **rank of each label inside
its terminal** in fixed ID order. This transcript is equivalent
to Y given C,T. Cover a rank if the label is in S. Supply Y_S and
one bit per position recording whether that position belongs to S.
These recover all covered ranks, even when no pair is jointly
covered. The masked transcript lemma gives

    H(Y | C,T) ≤ h [I(Π ; Z) + n + H(Y_S | C,T,Z)] = O(h² B).

Here I(Π ; Z | C,T) ≤ I(Π ; Z) since the coins are independent
and the remaining conditioning data are functions of Π and those
coins. The path simulator followed by posterior insertion on the
terminal orders proves the theorem. As usual use sorting on null
histories and fix a tape by averaging. The forest is never supplied
to the solver.

## Verification scope

[Lean](../../LinearMatroid/ContactForest.lean) verifies signed cost and
degree decoding given the two optimality conditions, geodesic tie
handling, radial distance and path propagation, and packing arithmetic.
[Finite tests](../../scripts/check_contact_forest.py) check lexicographic decoding
by exhaustive degree tables, threshold connectivity, contraction
and packing on binary and Vámos examples. The MST, information and
full algorithm arguments are written proofs.
