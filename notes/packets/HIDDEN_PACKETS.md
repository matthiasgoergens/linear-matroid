# Shuffled packets without seeing the packets

[Random prefix minors](PACKET_CONTEXT.md) allow arbitrary dependence
between a uniform packet order and marginally uniform internal orders.

[Interleaved packets](INTERLEAVED_PACKETS.md) allow overlapping runs
with a joint internal entropy charge.

Suppose the input consists of long runs in random order. The runs
can have very different lengths. Inside each run the order may be
fixed or random. We might know a short list of possible groupings,
or only a probability law. How do we use a run without identifying it?

**Theorem.** For every matroid there is an exact comparison tree
with linear expected cost under the following model. A hidden
variable Z of entropy O(n) specifies an **unordered** partition
into packets. Shuffle the packets uniformly, keeping each contiguous.
Within each packet either use a fixed order specified by Z or use
a uniform permutation. Uniform internal orders only need to be
marginally uniform given Z and the packet order. They may, for
example, all be copies of the same shuffle.

The tree sees only comparisons. This removes the supplied partition
from the two-level case of [packet greedy](PACKET_GREEDY.md).
No relation between the matroid and the partition is required.
The argument permits even exponentially many possible partitions
with no bound on packet size. As usual, prior computation, finding
components and all other unweighted operations are free.

More precisely, let Π be the full order, σ the order of the k packets
and b_i their sizes. Take any finite Z and any joint law satisfying
contiguity and the specified orders in the fixed packets. Put

    D = E_z [log₂(k!) − H(σ | Z=z)],
    D_in = E_{z,σ} Σ_random i [log₂(b_i!) − H(Π_i | Z=z, σ)].

The expected cost is

    O(n + I(Π ; Z) + D + D_in).                               (1)

In particular the hidden information charge is mutual information.
No assumption of conditional independence is needed. The solver
can sort on null histories and is correct on every strict order.

## 1. The algorithm

Assume n ≥ 4. Take h = floor((log₂ n)/2), N = 2^h. Sample N anchor
labels independently with replacement and sort them. Pick U uniformly
from 0 through N−1. Let R(x) count anchors at or before x, including
multiplicity. The integer R(x)+U has h+1 bits with leading zeros.
Each next bit given its prefix costs at most one comparison against
a known anchor. Boundaries outside the range give constant answers.

Run the following client of the [stopped path simulator](../channels/STOPPED_PATHS.md).
At stage m = 0,...,h every current problem lies in one cell of
the first m bits. Start with the whole matroid.

1. Split each problem into its connected components. Set aside
   components of size at most 2^m as terminal problems.
2. For each remaining component request the next bit of each label.
   Split into the two interval minors (restrict to the earlier side,
   contract it for the later side). At the end set aside all remaining
   problems, splitting into components once more.

These are exact reductions on every order. The simulator charges
O(n) plus the conditional entropy of the terminal paths given the
anchor data and coins. It can privately look further down paths.
Do not expose its extra answers to the client. The terminal problems
will be solved together in Section 5. None of these stopping decisions
uses the hidden partition.

## 2. Two distance bills

Fix the actual order and the partition, before anchor sampling.
Let G be the optimum. Use the undirected exchange graph at G.
It restricts by induced subgraphs under our interval and component
operations. Every connected current problem is connected in that
graph. See [canonical projections](../structure/HIDDEN_HIERARCHY.md#why-actual-cuts-respect-the-hidden-tree).

For each packet i let d_i be the nearest distance in **packet ranks**
to another packet joined to it by some exchange edge. Put d_i=k
if there is none. Then

    E Σ_i log₂(k/d_i) = O(n + D).                              (2)

To see this, condition on Z and send G in n bits. The graph on
packets is known, but we also know which endpoint of each edge
comes first. The winner is earlier than the exchangeable loser
and packets do not interleave. Use the [offset code](PACKET_GREEDY.md#2-paying-for-the-active-items)
on σ. In detail, mark a nearest incident neighbour's direction
at each nonisolated packet and keep the direction with greater
total savings. Incoming counts in unary identify the selected
arrows, since these choose simultaneous strict maxima of known
earlier sets or minima of known later sets. Send absolute ranks
for the rest and offsets for the selected packets. With
L = floor(log₂ k)+1, each offset saves floor((L−bits(d_i))/2)
bits up to constant overhead. Arrows are acyclic. Relative to
kL = log₂(k!) + O(k) bits the code therefore saves at least
a quarter of the sum in (2) less O(n). This proves (2).

For a label x in a random packet i let a_x be its nearest **internal**
incident exchange distance in label ranks, using b_i if absent.
Define e_x to be the minimum of a_x and the one-based distances
of x from either end of its packet. Then

    E Σ_random x log₂(b_i/e_x) = O(n + D_in).                  (3)

Given Z and σ, the interval minor on i is fixed and its exchange
graph at the local optimum is the induced one. Apply the same
code within each random packet. The two end terms add O(b_i)
by the factorial bound. Every global exchange neighbour of x
is at distance at least e_x, even across packet boundaries.

## 3. How long can a packet be queried?

At depth m the cell width in shifted sample counts is w = 2N/2^m.
For any two ranks separated by l ≥ 1, the probability of sharing
a cell is at most

    min(1, 8n/(l 2^m)).                                       (4)

Indeed a collision requires fewer than w hits in the l positions
between them (include the right endpoint). The binomial count has
mean z = Nl/n and variance ≤ z. For z ≥ 2w use Chebyshev to get
4/z, otherwise the bound is trivial. No conditioning on reaching
a stage is used.

Let t_i be the number of stages requesting a bit from at least one
member of packet i. These form an initial segment. We claim

    E Σ_i t_i = O(n + D).                                     (5)

Once 2^m ≥ b_i, a component still querying a member of i must
also contain a member of another packet. By connectivity some
exchange crosses from i to another packet in the same cell.
If d_i ≥ 2 this forces the cell to span at least d_i−1 labels
beyond one of the two ends of i. Test (4) at those two **fixed**
ends and distances, ignoring impossible directions. We need no
union bound over adaptive choices of labels. For d_i = 1 use
the trivial bound through h. Summing the geometric tail gives

    E_anchors t_i ≤ O(1 + log₂ b_i + log₂(n/d_i)).

Now Σ log₂ b_i ≤ n and k log₂(n/k) = O(n). Apply (2).

## 4. Describe all requested paths

Condition on the sorted anchor IDs, draws and shift. With Z available
to the decoder, replay the client in public label order, one level
at a time. The requests at this level are determined by earlier bits.

For each packet touched at a level send a constant-size header.
If all its labels have the same prefix through the next bit, send
that bit once. For a fixed-order packet containing an anchor, no
bits at all are needed. Its internal order and the position of the
first of its anchors in the sorted anchor list give every R(x).
A packet without anchors cannot split. Otherwise, for a random
packet split by this depth, send the requested bits individually.

The headers cost O(Σ t_i). For a random packet the probability
of being split through bit m+1 is at most

    min(1, b_i 2^m/n).

The next width N/2^m divides the shift period N. Conditional on
the sample, at most the sample-count difference between the packet
ends in each period of that width causes a split. The expected
difference is at most Nb_i/n.

For x to be queried at m it must still have an incident exchange
within its current component. This forces the cell to extend at
least e_x ranks to the left or right of x. By (4) the probability
is at most 16n/(e_x 2^m). Consequently the expected number of
individual bits sent for x is bounded by

    Σ_{m=0}^h min(1, b_i 2^m/n, 16n/(e_x 2^m))
        = O(1 + log₂(b_i/e_x)).

Below n/b_i and above n/e_x the two tails are geometric in 2^m.
This uses no independence between splitting and survival. By (3)
and (5) the conditional path entropy given Z and the anchor data
is O(n + D + D_in).

## 5. Order only packets that meet again

The terminal problems are disjoint. Join two packets if they
both meet a terminal problem, even without a direct exchange.
Given Z and the paths this graph is known. Its degree at i is at
most b_i 2^t_i unless i reached the final cap. Indeed each label
belongs to one terminal problem, and a size stop after m queries
has size at most 2^m. At the cap use degree ≤ n and
log₂ n ≤ 2(h+1) = 2t_i.

Orient this graph by σ. The indegrees determine the orientation
since any different orientation preserving them would reverse
a nonempty balanced edge set in an acyclic graph. Send the
indegrees in O(Σ_i (1 + log₂ b_i + t_i)) bits. We now have,
for each terminal problem, the ordered partition into its packet
intersections. Refine the fixed-order intersections into singletons.
Call the resulting tuple A. The decoder does not need the full σ.

For clarity let C denote the independent tape and sorted anchor
data and T the terminal paths. The tuple A can depend on Z even given Π.
Charge only the information the comparisons can reveal about A.

Apply [one bracket phase and a median step](../pivots/PURE_VOLUME.md#just-one-median-step)
recursively to all terminals with one shared posterior. In a call
project its proposed partition onto the current labels. Cut the
anchors and recurse within open pieces, pruning forced labels.
This algorithm never sees A. The informative comparisons cost
O(I(Π ; A | C,T)) in expectation, since each buys constant
information about A and all results are functions of Π and coins.
Forget private path lookahead before starting this solver. Thus
the **actual** combined information bill is

    H(T | C) + I(Π ; A | C,T)
       = I(Π ; T,A | C)
       ≤ I(Π ; Z | C) + H(T,A | C,Z)
       ≤ I(Π ; Z) + O(n + D + D_in).

The final inequality uses that conditioning on independent coins
and then revealing their sorted anchors consumes nonnegative
information about Z.

For the remaining bracket costs use the [one-gap argument](../pivots/CHECKPOINT.md#one-gap-at-a-time).
Mixed pieces pass on at most a fifth of expected call volume.
Once inside one proposed block, the problem stays in that packet.
Fixed blocks are singletons. For a random packet use the **original**
b_i positions, even if terminal components have overlapping spans.
At pure median depth zero these buffers are disjoint in labels.
At depth j the total size of buffers straddling any fixed internal
gap is at most b_i/2^j, since at most one median child straddles
it and later splits only divide the surviving mass. An active x
still has a neighbour at distance at least e_x in the packet.
Summing over gaps gives Σ_active e_x ≤ b_i²/2^j. At depths
2l and 2l+1 the visits with e_x ≥ b_i/2^l thus total at most
2b_i/2^l. The remaining visits per x are O(1 + log₂(b_i/e_x)).
Equation (3) and absorption of mixed visits finish (1). Fix a
tape by averaging as usual.

## Verification scope

[Lean](../../LinearMatroid/HiddenPackets.lean) checks the connected
crossing, shifted-cell collision and separation inequalities,
second-moment arithmetic and terminal degree sum. The coding,
expectation and full solver are written proofs.
[Tests](../../scripts/check_hidden_packets.py) check directional contacts,
terminal graph degrees and every rank of projected fragments in
2,000 sampled binary and Vámos examples.
