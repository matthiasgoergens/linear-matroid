# Which mistakes can we switch independently?

Suppose we know some comparisons R, including their transitive
consequences. A rectangle U < V means that every label in U is
known to precede every label in V. For example one selection can
supply a rectangle containing quadratically many comparisons.

Here is a way to use such information without sorting the boundaries.
Let n be the number of labels and b = ceil(log₂(2 + log₂(n+1))).
Supply O(n/b) rectangles in R. Erase the covered arcs from the
**transitive closure**. Suppose that after setting aside z labels
the remaining undirected graph is h-colourable. Write d for the
[maximum independent batch gain](../batches/BATCH_GRAPH.md) under R.

**Theorem.** On any matroid there is a prediction H, itself a basis,
computable with expected O(n) additional comparisons such that

    |H − G| ≤ z + h d,                                         (1)

where G is the true optimum in strict cheap-first order. The cost
is in expectation on each order. The error inequality is pointwise.
Structural work is free. The procedure needs neither a colouring nor
the numerical bounds.

For constant h this needs d only a small constant fraction of n for
[prediction and repair](../repair/PREDICT.md), compared with O(n/b) for
[unrestricted comparisons](UNSORTED_ANCHORS.md). There is a price.
The rectangles and residual graph condition are additional hypotheses.
For example, with no rectangles, h can be the height of R, using
longest-path levels. With rectangles the height itself can be unbounded.

**Packet version.** Suppose the n labels come in p = O(n/b) packets.
Let e be the maximum over extensions of R of the fewest winner bits
one must flip to get a cheap prefix in every packet. For any fixed
positive integer a, with expected O_a(n) comparisons we can obtain

    |H − G| ≤ z + h min(d, 2e + n/a + p).                     (2)

In particular for bounded h the allowed packet error for a fixed
prediction accuracy is linear, saving the growing factor in
[one flipped coin](PACKET_FLIP.md) in this regime. Unlike the
[earlier colour criterion](PACKET_SPLICE.md), we colour labels,
not packets or transfers. Even a height-two R can compare every
pair of packets, by giving each packet a low and a high label and
placing all lows before all highs. No colour bound on that packet
graph is needed.

## Making a clock

Use positive even true positions w and public tie IDs following R.
For each supplied rectangle U < V with nonempty U, put a marker
immediately after the maximum of U, at time max w(U) + 1. Assign
this lower bound to all of V. Give every label a default of zero.
Give y the largest lower bound assigned anywhere in its closed
R-downset. The resulting clock t is monotone on R and t ≤ w.
For each covered arc x < y we have the stronger w(x) < t(y).

Compute H by greedy on (t, ID). Here is how to pay for this step.

* Find all rectangle maxima using [shared extrema](../../THEORY.md#verification-and-sampling).
  Find the supplying marker at every label by a second such batch.
  Both batches have O(n) queries over at most n keys.
* There are O(1+n/b) distinct keys. For a set of keys use the rank
  of the union of their timestamp classes as a submodular function.
  [One joint forest](../batches/JOINT_FOREST.md) gives its greedy increments
  with expected O(n) comparisons, using a unary code of length O(n)
  for the counts. The bottom key is known. The +1 offsets are all
  identical so comparing markers only compares original labels.
* Recover H from these counts by minimising the sum of IDs among
  matching bases, using free enumeration. Indeed greedy for the
  proxy is uniquely optimal using hidden timestamp ranks as primary
  costs and IDs as a small perturbation. Every matching basis has
  the same primary cost. See [the count argument](PACKET_ANCHORS.md).

For (2) first divide each packet of size m into consecutive chunks
of size ceil(m/a), possibly shorter at the end. Learn the sets by
linear selection for fixed a. Add the rectangles from each chunk
to the next, at most ap of them. For clarity R may still refer to
the old order. These extra rectangles guarantee w(x) < t(y) for
every x in an earlier chunk than y of the same packet. The
intermediate orders below respect all chunk boundaries. Thus we
can even measure e only over extensions respecting the boundaries.
We do not require them to respect incidental selection comparisons.

## The independent moves

Put D = H − G. Draw an edge between x,y in D if

    x <_R y    and    w(x) > t(y),

or conversely. These edges are uncovered. For **any independent
set A** of this graph, all 2^|A| patterns of winner bits on A
occur by advancing just those labels independently, leaving every
other label at one fixed position throughout.

To prove this, first raise each x in A to its real position and
propagate that change to all its successors. The resulting times are

    u(z) = max({t(z)} ∪ {w(x) : x ∈ A, x ≤_R z}).

They lie between t and w and are monotone on R. Now choose any
K ⊆ A. Reset exactly K to their proxy times, leaving all other
times at u. This is legal. For y in K every strict predecessor z
has u(z) ≤ t(y), since each x contributing through z is a strict
predecessor of y in A and independence gives w(x) ≤ t(y).
Ties throughout use the same IDs.

Each reset label wins. It stayed at proxy time while other labels
could only move later relative to the proxy. Each unreset member
of A loses. It stayed at its true time and all its true predecessors
are still earlier. Both conclusions are the greedy rank test.
The start K = ∅ and end K = A therefore realise a single batch
gaining at least |A| winners. This is stronger than merely exhibiting
many different compatible answers.

In particular |A| ≤ d. Apply this to the h colour classes restricted
to D, ignoring the z exceptions. This proves (1). The proof only
needs a colouring on D, so one can also use any smaller bound proved
for the actual interference graph. The graph itself is for analysis.

## Charge a whole colour in one extension

Inside each packet split A at a chunk boundary as near as possible
to half its local size. If the two sides contain l and r members,
then |l−r| is at most the largest number of members of A in one
chunk of this packet. Indeed the two consecutive boundaries around
half are at most that far apart.

Reset precisely the right sides, simultaneously in every packet.
In this one extension the left sides lose and all the right sides
win. All left labels precede all right labels in the same packet.
Any prefix therefore pays at least min(l,r) bit errors there.
Summing gives

    |A| ≤ 2e + Σ_packets max_chunks |A ∩ chunk|.

The sum is at most n/a + p. Apply this to each colour class to
obtain (2). There is no loss from padding or moving the predicted
boundaries. We return the actual proxy basis H.

The coefficient 2 in the last inequality is sharp. In true order
0,…,7 take parallel pairs 0/1, 3/4 and 6/7, and coloops 2 and 5.
Use packets (1,4,7), (0), (2,3), (5,6) with singleton chunks.
Take R to consist of 2 < 3 and 5 < 6 and tie order 1,0,2,3,4,5,6,7.
Use just the chunk markers. All three members of the first packet
win in the proxy and lose in reality. They form an independent A.
Only that packet can need corrections and three bits need at most
one. Hence |A| = 3 = 2e + 1.

## Limits and verification

One long chain shows why a small rectangle budget alone need not
give small h. On a chain every rectangle can be enlarged to one
cut. With k cuts there is an untouched run of size at least
n/(k+1), a clique in the remaining graph. Yet a chain needs no
comparisons to optimise. Using only actual disagreements can matter.

[PacketDisagreement.lean](../../LinearMatroid/PacketDisagreement.lean)
proves simultaneous legality, the exact pattern of greedy bits on
A and fixed times outside A, preservation of separated arcs, and
the numerical cut and budget lemmas. The construction of rectangles,
colouring argument and cost composition are written proofs.
[The checker](../../scripts/check_packet_disagreement.py) enumerates extensions
on small binary instances, tests all independent subsets of D and
all choices of K, and includes the tight example.
