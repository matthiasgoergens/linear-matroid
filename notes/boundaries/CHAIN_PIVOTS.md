# Deterministic linear comparisons for a fixed number of rank functions

[Frontier slopes](FRONTIER_SLOPES.md) give a randomised reduction with doubly logarithmic dependence on the number of supplied ranks.

See [advancing packets](../packets/PACKET_SHIFT.md) for a bound using just one partition.

**Theorem.** Suppose the rank of M is the pointwise minimum of k matroid
rank functions on the same n labels. Given their unordered greedy bases
in the same strict order, one can compute the greedy basis of M using
O(kn) further comparisons, deterministically.

In particular a cover of the cyclic flats by k laminar families gives
O(kn) deterministic comparisons altogether. This removes the extra
log log n in the [packet list algorithm](../packets/SIGNATURE_PACKETS.md), including
for three ranks. No sampling or repair is required. All unweighted work
is free, including searches for chains, antichains and the cover itself.
We minimise and break ties by label.

## What the algorithm needs

Let P be a known partial order respected by the unknown weights. Call an
antichain a packet if, in every linear extension, its true winners form
an initial segment in its internal order. Packet membership is hereditary
under taking subsets. We may work with any known hereditary subfamily
of such packets.

Suppose every antichain of size a contains a packet of size at least a/q,
with q ≥ 1. Then we need only **O(n (1 + log q)) comparisons**. No colours
need be given if we enumerate linear extensions to test packets.

For the rank theorem, record each auxiliary basis's fundamental exchange
inequalities as in [the two-rank proof](TWO_RANKS.md). On ideals of P
each auxiliary rank is the count of its basis labels. Colour each label
by its k membership bits. Two simultaneously available labels of the
same colour raise exactly the same counts, so they give equal increments
of their minimum. By the [incomparable pair lemma](FRONTIER.md) every
monochromatic antichain is a packet. Indeed, if x loses before y wins,
add the missing predecessors of y just before x. When x and y are
incomparable, x still loses and y still wins by diminishing returns,
contradicting equal increments. Thus q ≤ 2^k suffices. The same reasoning
applies to a minimum of k modular counts with constant offsets
on ideals, provided it describes the target rank there.

For the laminar application use the actual ranks as upper quotas with
a root cap in each family. At least one relaxation agrees at each set
since the cyclic core of its closure witnesses its rank. See
[the rank calculation](TWO_RANKS.md#two-laminar-families-suffice).
Each auxiliary solve takes at most [35n comparisons](../heaps/DIRECT.md).

## One round

Keep P fixed throughout, using its induced order on remaining labels.
Contract certified winners and delete certified losers. This preserves
the true answer on the remaining labels since the original optimum
obeys all fixings. **We never assume the auxiliary rank representation
survives taking a minor.** All packets refer to the original answer.
Even a packet split across many rounds still has the initial-segment
property on its remaining labels.

Write B = 2^b with b = max(1, ceil(log₂ q)). Greedily remove a largest
available packet from the remaining labels, then another, until all
labels have been partitioned. Do this afresh each round without weight
comparisons. Put packets of sizes in [B^i, B^(i+1)) into layer i and
write mᵢ for its total number of labels.

**Width bound.** At the start of layer i no remaining packet has size
B^(i+1). Hence this layer has width at most q B^(i+1) ≤ B^(i+2).
Partition it into at most that many known chains by Dilworth's theorem.
The same bound follows by partitioning each colour separately.

Choose j maximising 2^j mⱼ and put m = mⱼ. The following is the entire
weight-dependent part of the round.

1. In each packet of layer j expose the middle labels by two linear
   selections. For size s drop floor(s/4) from each end for this step.
   At least half remain. Each middle label has at least s/4 labels
   weakly before it and at least s/4 weakly after it in the packet.
2. Choose at most B² of the known chains of layer j that together meet
   the middles of packets of total size at least m/3. Pick **one**
   such pivot per hit packet. The construction is below.
3. Merge the pivots into one sorted list using their chain orders. Find
   each pivot's position against every layer chain, without sorting
   the chains against one another. This gives every pivot's full cheaper
   set among the remaining labels. Test the greedy rank increment in
   the current minor.
4. A winning pivot certifies itself and every cheaper packet member.
   A losing pivot certifies itself and every dearer packet member.
   Retire those labels.

**Coverage in step 2.** Give each unhit packet weight equal to its size.
Its middle meets at least B^j/2 different chains by incomparability.
If unhit weight is u, some chain therefore hits weight at least
u/(2B²), by averaging over at most B^(j+2) chains. Greedily take such
a chain B² times or until done. If weight h has been hit by the end,
each step hit at least (m−h)/(2B²), so h ≥ (m−h)/2. This also holds
on early completion. Thus at least m/12 labels retire. The list length
t is at most m/B^j, since each pivot represents a distinct packet.

## Why narrow layers do not pay for many pivots

Merging the pivot chains costs at most 2bt comparisons. The issue is
locating these pivots against **every** layer even when m is a small
fraction of the input. Use this elementary asymmetric merge. To locate
a sorted list of length v against one of length u, merge every 2^a-th
label of the first list with the second. Then binary search for each
second-list label inside its remaining gap. There are at most 2^a
possible positions. At most

    floor(v / 2^a) + (1+a) u

comparisons give the complete interleaving. Remove pivots from the
other chains first so the lists are disjoint.

* **Layer j+d, d ≥ 0.** Thin the pivot list with stride B^(d+2) 2^d.
  There are at most B^(j+d+2) chains, and mⱼ₊d ≤ m/2^d. Summed over
  those chains the cost is at most

      m/2^d + (1 + b(d+2) + d) m/2^d.

* **Layers j−1 and j−2**, when present. Thin the pivots with stride
  B². Each layer has at most B^(j+2) chains and at most 4m labels,
  giving at most m + (1+2b) 4m comparisons per layer.

* **Layer j−d, d ≥ 3.** Now thin each layer chain with stride 4^d.
  The sum of sampled lengths is at most 2^d m / 4^d, and the pivot
  list is charged once per chain. The bound is

      m/2^d + (1+2d) B^(j−d+2) t
          ≤ (1 + 4(1+2d)) m/2^d.

Since the sum of (d+1)/2^d for d ≥ 0 is four, the whole round costs
O(bm). Charge to the at least m/12 labels permanently retired. This
proves the bound even if the number of rounds is large.

## Remaining question

[Noisy pivots](NOISY_PIVOTS.md) allow a polynomially sublinear number
of hidden exceptions on the actual order with exact expected linear
comparisons for bounded q.

For arbitrary matroids a sufficient goal is to learn, in O(n) expected
comparisons, an order for which every antichain has a packet of at least
a fixed fraction of its size. The bound also works with bounded expected
log q. This has no universal proof here. For example, without comparisons
a direct sum of many parallel pairs need not have large packets across
pairs. One can separate the components first.

The cost analysis counts comparisons only. Finding the largest packet by
enumeration and repartitioning each round could be extremely expensive.

## Implementation and evidence

[scripts/chain_pivots.py](../../scripts/chain_pivots.py) takes the full predecessor relation
on integer labels, a colour dictionary, an unweighted rank function
and a strict comparison oracle. It uses bipartite matching for the
monochromatic antichains and chains, groups of five for selection and
the power-of-two merge above. The alternative definition of packets
via all linear extensions is only needed for the more general theorem.

[ChainPivots.lean](../../LinearMatroid/ChainPivots.lean) verifies the coverage
inequalities, the stride charges, their geometric sum and the conversion
to cost per retired label. For example, charging at most 70m for two
selections using the existing 35n solver, each nearby lower layer at
most 13bm, and a bound 9b(d+1)m/2^d for each other layer gives at most
2040b comparisons per retired label in this accounting. The example
Python selection routine has its own linear constant. The incidence
hypotheses, poset decomposition, merge implementation and connection
of the pivot queries to matroid minors are paper arguments. The
[incomparable pair lemma](../../LinearMatroid/Frontier.lean) is in Lean.

Run `python3 -B scripts/check_three_ranks.py` for all 40,320 orders on the
Vámos matroid. The checker verifies the minimum-rank identity on
all subsets and constructs P and the colours from the three answers
alone. Run `python3 -B scripts/check_chain_pivots.py` for binary, Vámos and
multiscale uniform inputs and direct tests of the merge bound. It
also checks a simpler randomised variant. With dyadic layers, choose
j maximising 2^(j/2) mⱼ and try a uniform chain from that layer.
A packet of size s has expected progress at least s² divided by four
times the chain count, by summing the number certified by each of its
possible pivots. The deterministic algorithm above is the one used
for the theorem.
