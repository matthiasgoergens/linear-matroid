# Let the hidden packets overlap

The [hidden packet algorithm](HIDDEN_PACKETS.md) can tolerate
interleaving chosen **after** seeing the internal orders. Number
packets by first appearance, starting at one. While reading the
input in increasing order, let a be the largest packet index seen
so far, including the current label. Require that a label of packet
i satisfies

    i ≤ a ≤ i+w.

Thus at most w other packets start between a packet's first and
last labels. This bounds the number simultaneously open. The converse
can fail for one long packet containing many short ones.

Let Z specify an unordered partition and the internal permutations
of any designated fixed packets. Write σ for the first-appearance
order of the k packets and V for the tuple of the remaining internal
permutations. With b_i the sizes define

    D = E_z [log₂(k!) − H(σ | Z=z)],
    F = E_{z,σ} [Σ_random i log₂(b_i!) − H(V | Z=z, σ)].

**Theorem (written proof).** On any matroid an exact comparison
tree has expected cost

    O(n log₂(2+w) + I(Π ; Z) + D + F).                         (1)

The tree may use the law in its design. It sees only comparisons.
All structural operations are free. Unlike the contiguous theorem
this charges the **joint** internal deficit. For example take any
of exponentially many hidden partitions, uniformly shuffle their
names and independently shuffle the random packets. Start packets
in that order. A scheduler with full knowledge of all shuffles and
the matroid can output any eligible next label, provided the window
condition holds. For fixed w this gives linear expected comparisons.

Write B = n log₂(2+w) + D + F. Use the same stopped client, sampling
and notation as in HIDDEN_PACKETS. Only the last solver changes.
Assume w ≤ n^(1/4), since otherwise full sorting meets (1).

## 1. A packet can point in the wrong direction

Keep d_i as the minimum distance in σ to a different packet incident
by a basis exchange, or k if none. Direct cross-packet exchanges
from winner to loser. The packet graph is known given Z and the
optimum G, but it can now have cycles. Every edge j → i has
j ≤ i+w, since the winner precedes the loser.

Mark at each packet with a neighbour whether a nearest one is
incoming or outgoing. Replace an incoming choice by the latest
incoming packet in σ, and an outgoing choice by the earliest
outgoing packet. The new distance is at most max(d_i,w).
Indeed a latest incoming index lies between the marked index and
i+w, and an earliest outgoing index lies between i−w and the marked
index. The directions here refer to exchanges, not to σ.

For the [distance code](PACKET_GREEDY.md#2-paying-for-the-active-items)
send G and the marks. Incoming-choice rows and outgoing-choice rows
each have their own vector of destination counts, sent in unary.
Within each family the destinations uniquely optimise the sum of
ranks over independent row choices, so the counts recover them.
Keep arrows pointing to earlier indices or those pointing to later
indices, whichever saves more. A bit per packet identifies the
retained rows. Now the offset decoder is acyclic. The loss compared
with distance d_i is O(log₂(2+w)) per packet. Consequently

    E Σ_i log₂(k/d_i) = O(B).                                 (2)

For a packet of at most 2^m members to continue at level m it still
needs a cross-packet exchange in the cell. If d_i > 2(w+1), the
first-appearance indices of the other endpoint and i differ by at
least d_i. At every occurrence of i the running maximum is in
[i,i+w]. Thus the cell must reach at least d_i−w positions beyond
the first or last occurrence of i, since the running maximum advances
by at most one per position. Apply the [collision estimate](HIDDEN_PACKETS.md#3-how-long-can-a-packet-be-queried)
at these fixed extremes. For smaller d_i charge all h+1 levels,
at cost O(1 + log₂(n/d_i) + log₂(2+w)). With t_i the number of
queried levels this proves E Σ t_i = O(B) as before.

## 2. Individual path bits

Write s_i for the span in label positions from first to last,
inclusive. At each position at most w+1 such spans overlap, so

    Σ s_i ≤ (w+1)n,   Σ b_i log₂(s_i/b_i) ≤ n log₂(w+1).       (3)

The second inequality is Jensen. A fixed packet meeting a sampled
anchor anywhere in its span can send all R values in internal order
as a nondecreasing sequence. Use one flag per packet and for those
flagged give the initial count and successive increases, in unary
for the increases. The initial counts take O((w+1)√n log n) bits
in total, since there are at most (w+1)N flagged packets. The sum
of the increases is at most (w+1)N. The bill is O(n). Fixed packets
without such anchors send one common bit at each requested level.

For a random label x in packet i let l_x be the distance in **full
label ranks** to its nearest exchange neighbour, capped at b_i
and set to b_i if none. Then

    E Σ_random x log₂(b_i/l_x) = O(B).                        (4)

To prove it encode V given Z and σ. Send G and the word of packet
names, using O(n log₂(2+w)) bits. At each position the next packet
is new or among the last w+1 opened. The word translates internal
ranks into global ranks. In one code send all random winners'
internal ranks literally. For each random loser with an exchange
neighbour at distance below b_i, encode the full-rank offset from
its latest exchangeable winner with the [short cell code](../entropy/ORDER_ENTROPY.md#why-an-expensive-order-can-be-compressed)
at width floor(log₂ b_i)+1. Otherwise send its literal internal
rank. One tag per label suffices. The decoder knows every winner's
global rank, including fixed winners. Use a second code with the
roles reversed, predicting each eligible random winner from its
earliest exchangeable loser. Both recover V. Comparing their mean
lengths with twice H(V | Z,σ) gives (4).

In the path message use a common bit until the packet splits and
individual bits thereafter. For each random x the individual bill
is bounded in expectation over anchors by

    Σ_m min(1, s_i 2^m/n, 16n/(l_x 2^m))
       = O(1 + log₂(s_i/l_x)).

The split probability uses the two ends of the full span.
Survival requires an incident exchange in the same cell, so the
second tail still uses two fixed ranks. Equations (3) and (4)
close the path bound.

## 3. Terminal words

Let C contain the sample draws, shift and sorted anchor data. Write
T for the terminal paths. As in [the terminal graph proof](HIDDEN_PACKETS.md#5-order-only-packets-that-meet-again)
send the orientation by σ of the graph joining packets meeting
the same terminal component. This takes O(B) expected bits given
C,T,Z. The graph and indegrees recover σ restricted to each such
component's packet names.

In each terminal component send the **word** of packet names,
in its induced order. The restricted σ need not equal the local
first-appearance order. In the list of present names sorted by σ,
let j be the index of the first name still unseen locally, or the
list length plus one if exhausted. The next name has index i with
|i−j| ≤ w+1. If i is ahead, the unseen earlier name j must still
occur after i and hence lies at most w positions back in σ.
If i is behind, the name at j−1 has already occurred (unless j=1),
giving the other bound. Restricting σ only shortens distances.
Thus O(n log₂(2+w)) bits suffice. Denote all this orientation
and word data by A. We have

    H(T,A | C,Z) = O(B).                                      (5)

This code does not specify the order of random labels within any
packet fragment.

## 4. Fill the slots with a product reference

Take the direct sum of all terminal minors and concatenate their
actual orders in a public order of components. Cross-component
comparisons in this artificial order can be answered for free.
Call the concatenation Y. Conditional on C,T apply the
[hidden product theorem](../entropy/ANCHOR_INFORMATION.md) with hidden data
(Z,A). Private lookahead is forgotten. Including the stopped
paths, the information part costs at most

    H(T | C) + I(Y ; Z,A | C,T)
      ≤ I(Π ; Z) + H(T,A | C,Z).

Indeed Y is a function of Π and the client data, and the sample
coins are independent. It remains to bound the conditional
divergence of Y from the following product reference.

Make one disjoint real interval for each slot in the concatenation.
Each fixed label knows its exact slot by Z and the terminal word.
Give it a uniform key there. For each random fragment f (one packet
in one terminal) of size u_f, give each of its labels an independent
key obtained by choosing a uniform slot from the span of that
fragment and sampling uniformly inside. Write v_f for the length
in slots of that span. The probability of the realised Y is at least
the probability of every label choosing its realised slot. Hence

    −log₂ Q(Y) ≤ Σ_f u_f log₂ v_f
               ≤ Σ_f log₂(u_f!) + O(n log₂(2+w)).

The spans in a terminal overlap at most w+1 times since they are
restrictions of full spans. Use (3) on fragments and the factorial
bound, allowing also fixed fragments in the Jensen estimate.

To lower-bound the target entropy, let J = Σ_random i log₂(b_i!)
and K = Σ_f log₂(u_f!). Given Z,σ the sample coins cost no
information about V. The sorted sample costs O(n) bits and T,A
cost O(B) more by (5). Thus

    H(V | Z,σ,C,T,A) ≥ E J − F − O(B).

Given Y too, each fragment is internally ordered. Interleaving
these lists back into the original random packets leaves at most
2^(J−K) possibilities for V. Therefore

    H(Y | Z,A,C,T) ≥ H(Y | Z,σ,A,C,T) ≥ E K − F − O(B).

Subtracting this entropy from reference cross-entropy gives O(B)
expected divergence. This proves (1). The reference uses only
terminal data and Z, never the full first-appearance order. Fix a
tape by averaging for a deterministic tree.

[Lean](../../LinearMatroid/InterleavedPackets.lean) checks the index and
distance bounds and entropy cancellation arithmetic.
[Finite tests](../../scripts/check_interleaved_packets.py) exercise the directional
extrema, restricted words and slot volume on binary and Vámos
examples. The probability and comparison-tree proof remains written.
