# Closing a component when it grows too large

[Chunk prices](CHUNK_PRICES.md) extend the iterated-logarithm dependence on packing size to arbitrary excluded direct sums.

**[Counting future splits](FUTURE_TREES.md)** gives deterministic
prediction and exact expected O(n H log₂(2H)) comparisons on every
matroid, H = 1 + log* n. A single pass prices each split by how
many continuation trees it leaves. Lean verifies the core accounting.
The complete algorithm has a written proof.

**[Recover hidden blocks from earlier probes](FLOOD.md).** On
arbitrary matroids the expected comparison bound is now
O(n H log₂²(2H)), H = 1 + log* n. Each successful probe helps
decode the next pass. Only exceptions need extra edges in the
message. This is a written proof with partial Lean verification.

**[Nominate or describe a smaller forest](DENSE_SEAL.md).** For
H = 1 + log* n the general expected comparison bound improves to
O(n H² log₂(2 + log₂ H) / log₂(2H)). The written proof uses
nominations when many vertices have low internal degree and a
compressed description of connected dominating sets otherwise.
Lean verification is partial.

[Sharing basis descriptions](../prices/SHARED_PRICES.md) pays for the optimum
once across adaptive splits. With H = 1 + log* n, sparse internal
landmarks give O(n H log₂(2H)) expected comparisons. The earlier general
bound was O(n H²).

[Depth of direct-sum packings](../cuts/PACKING_DEPTH.md) refines the
iterated-logarithm bound by combining low-connectivity cuts with
an order code that pays according to each block's size.

**Theorem (written proof).** On every matroid with n labels, a Las
Vegas algorithm finds a minimum basis in expected

    O(n (1 + log* n)²)

weight comparisons on every order. Here log* counts iterations of the
binary logarithm to reach at most one. Break ties by public ID. All
unweighted computations, including exhaustive searches, are free.
This gives no efficient overall running time.

The main step costs O(bn) comparisons. It produces disjoint ordinary
minor problems of size at most ⌈log₂ n⌉ plus a small number of fixed
decisions. Solving the problems exactly would give a prediction with
O(n/b + n/log n) errors in the worst case. We can instead predict recursively,
adding the errors across levels. We can require the prediction
to be a genuine basis by imposing an unweighted ordering test.

The same construction gives a [transfer for excluded direct sums](#6-excluding-a-direct-sum)
with **no line-length or representation hypothesis**.

## 1. Describe the hidden partition

For now suppose we see the entire increasing weight order and its
greedy basis G. This is only for constructing advice. Use the directed
fundamental graph with arcs b → y when b belongs to G, y does not,
and G−b+y is a basis. Every arc points forward in weight order.

For any subset U, write

    M_G(U) = (M / (G − U)) restricted to U.

It has basis G ∩ U and exactly the induced fundamental graph, by
lifting swaps. Its components are the ordinary undirected components
of that graph. Indeed no exchange crosses a graph component, so
each component is spanned by its own basis labels. The ranks sum
to the full rank. Conversely each exchange lies on a circuit.
Projection again inside U gives exactly the projection on the
smaller set.

Start with all winners present as isolated vertices. Process outsiders
one by one in increasing order. Insert the outsider and its edges
to still present winners. Whenever its new connected component
has **more than a** labels, close the entire component as a block,
removing its vertices permanently. Call this last outsider its
trigger. Take a ≥ 1. At the end each remaining component is its
own terminal block.

* Every closed block is connected, has at least a+1 labels, and
  deleting its trigger leaves components of size at most a.
  This last assertion is about the projected matroid too, since the
  trigger is outside the displayed basis. All terminal blocks have
  size at most a.
* Every crossing arc goes from an earlier closed block to a later
  block. A still present winner adjacent to an inserted outsider
  joins its component and they cannot part. Hence a crossing arc
  means the winner was already removed **before the outsider was
  processed**.
* Every winner of a closed block is cheaper than its trigger.
  It has a neighbour in this connected block and that neighbour
  was processed no later than the trigger.

There is no requirement that the blocks themselves be weight
intervals. In particular we do not disclose how each outsider
interleaves with the triggers.

## 2. Send the partition in linear bits, without its order

Send G. Choose an undirected spanning tree of each block and send
only the degrees in the resulting forest, in unary with terminators.
There are less than 3n degree bits for nonempty input. Decode by
finding **any** forest in the fundamental graph with these degrees.

Why does it give the right partition? At a prefix of the hidden
block order the sum of winner degrees minus the sum of outsider
degrees is zero, since the true forest stays inside blocks. The
decoder sees the same degrees. Its internal edges cancel and all
crossing edges point out. So it has no crossing edge there. This
holds at every boundary, even though the decoder does not know
the boundaries. The edge count is fixed by the degrees, hence there
is no room to split any tree further. This is a variant of the
[forest encoding](../entropy/CONTACT_FOREST.md) without split times.

Name the triggers by an n-bit mask. This identifies the blocks
that were closed, one trigger each. There are s ≤ n/(a+1) of them.
For a = ⌈log₂ n⌉ even an arbitrary permutation of those blocks
costs at most n more bits, using s indices. Terminal blocks have
no edges to one another and may be put last in public order.

## 3. Prices pay only for crossing edges

Number absolute ranks from 1 to n. Also send the set of trigger
ranks as an n-bit mask. They go in increasing order, so we now
know which rank belongs to which closed block.

Give every winner in a closed block the price equal to the trigger
rank there. Give every outsider the largest price on any of its
**crossing** in-neighbours, or zero if there are none. Give remaining
winners price n. On every crossing edge b → y the facts in Section 1
give

    rank(b) ≤ p(b) ≤ p(y) < rank(y).

No such condition is needed inside the blocks. The complete
description uses at most 7n bits with padding. In particular we
can enumerate a public price menu of size at most 2^(7n) without
comparing any weights.

Apply Sections 1–3 of [the price search](../prices/PRICE_CHAIN.md) with
parameter b ≥ 1. For clarity, the b in this parameter is unrelated
to the letter used for a basis element. We need its intermediate
edge guarantee. In O(bn) comparisons it produces a partial order P
such that, at the true hidden partition, **all crossing edges are
certified in their forward direction except those incident to a
set Z of size at most 21n/b**. This uses (7n+2 log₂ L)/b
there. Only the endpoint inequalities for the edges of interest
enter the proof.

## 4. Choose a partition we can actually use

The algorithm knows P. Search all bases A, partitions, marked
triggers and sets Z minimising |Z| subject to the following tests.

* Order the blocks so that every crossing exchange at A goes
  strictly forward, **including exchanges incident to Z**. Section 1
  gives such an order for the hidden witness.
* Every terminal projection M_A(U) has size at most a.
* There are at most n/(a+1) triggered blocks. Each has one
  marked y outside A and all components of M_A(U) minus y
  have size at most a.
* Every crossing exchange at A with both endpoints outside Z is
  certified by P, insider before outsider.

The hidden witness proves feasibility and the same worst-case bound
on the minimum |Z|. The choice need not be consistent with the
true optimum. We never receive the true price vector.

If we solved each M_A(U) exactly, the union would miss at most
|Z| true winners, by [the improving cut lemma](../exchanges/IMPROVING_CUTS.md).
Indeed all crossing improvements are covered by Z. One can also
use the weaker 2|Z| by forcing the decisions of A on Z both
globally and locally. This erases all crossing improvements,
so the forced problems agree. Forcing each bit costs at most
one exchange on each side.

Now **predict that every trigger loses**. Deleting it preserves
rank since it is outside A. This costs at most one additional
missed winner per triggered block because all surviving winners
remain winners. Split the resulting problems into components.
This gives disjoint minor calls of size at most a. Their ranks
sum to the parent rank. Any rank-sized predictions on these calls
give a rank-sized global prediction, potentially dependent. Its
number of missed winners is at most

    |Z| + n/(a+1) + sum of the children's misses.                (1)

The algorithm uses neither the actual within-block optima nor
any oracle for the trigger decisions.

### Why the predictions can always be bases

The ordering test gives more than the error estimate. For **any**
choice of bases in the projected blocks their union is a basis of
the parent. Thus even a solver that never sees the true weights
inside a block can make a feasible local choice independently.

To see this, split the blocks at any boundary into a prefix U
and suffix V. No exchange goes from a winner in V to an outsider
in U. Hence A ∩ U spans U by fundamental circuits. In particular
the right projection contracts a basis of U and is exactly M / U.

Take any basis L of the left projection. It is independent in M
and has size |A ∩ U| = rank(U), so it spans U too. Contracting L
has the same effect on V as contracting U. Thus any basis R of
the right projection combines with L to give a basis of M.

Peel off the blocks in order. Each projection retains its part
of A as a basis and induces the original exchange graph on its
labels, so the argument repeats. This also shows the left
projection is the restriction to U. Indeed adjoining A ∩ V to
U raises rank by its entire size, so it does the same on every
subset of U by diminishing returns. Consequently each block
problem is just the restriction to that block after contracting
the preceding blocks.

Deleting a trigger preserves rank, and a component split can use
any order since no exchanges cross. At a deeper call the algorithm
may choose an entirely new reference basis. Induction gives an
actual predicted basis H, equivalently a greedy scan in the
recursive block order, placing each trigger last in its block.

There is also a simultaneous guarantee for cuts. Concatenate the
terminal sets and singleton triggers in this order. The predicted
basis saturates every prefix U of these sets. Therefore for **every**
weight order consistent with the final comparison transcript,

    rank(U) − |G ∩ U| = |H ∩ U| − |G ∩ U| ≤ |H − G|.

The deterministic error budget below bounds the right side
uniformly. No union bound over prefixes is needed. The same
mistake can be counted at many prefixes, so this alone does
not bound the sum of their slacks.

## 5. Iterate the logarithm and repair once

Start the predictor at size n. Use a = ⌈log₂ m⌉ at a current size
m above 2^1024, and sort smaller instances directly. This large
constant is only for a simple error budget. Let H = 1+log* n
and keep b = 32768 H fixed throughout this prediction. There are
at most H splitting levels by the power-tower definition of log*.
Each level has total size at most n. The deterministic gap tree
in [the price search](../prices/PRICE_CHAIN.md) gives total cover cost
in (1) at most 21n/32768. The older 102n/32768 budget also suffices.

Charge the trigger term uniformly to each current label at rate
1/(a+1). Down any path the successive a values more than halve
until stopping. Hence the total trigger charge is at most 2n/1024.
The combined worst-case misses are below n/96, even with the weaker
2|Z| bound. Comparisons cost O(nH²), including all terminal sorting.

Only now do we need randomness. Apply [prediction and repair](../repair/PREDICT.md) on every recursive exact
call, reversing the dual when necessary. That argument needs only
rank-sized predictions and an expectation bound on each fixed order.
The expected total size of its three children is at most 31/32
of the current size. H is nonincreasing on minors. Summing the
geometric series proves the stated Las Vegas bound.

## 6. Excluding a direct sum

Let a minor-closed class exclude N₁ ⊕ … ⊕ Nₜ. Suppose expected
linear comparisons are available on each subclass excluding Nᵢ
separately. Then they suffice on the entire class. As usual the
terminal algorithms may be different for different i.

In Section 1 close a connected component of size at least two
as soon as its projection contains every Nᵢ as a minor. Now
terminal components and components left after trigger deletion
are singletons or have a known solver. The crossing argument
and degree code are unchanged.

In the partial order generated by crossing arcs on closed blocks,
every antichain has size less than t. Indeed the projection on
its union has the indicated blocks as direct summands since
there are no edges between them. With t blocks take the i-th
minor in block i, a contradiction. Therefore the actual order
of the closed blocks costs O(n log₂(2t)) bits by repeatedly
specifying one of at most t available minima. This avoids paying
for their arbitrary permutation even when s is linear.

Run the price search and choose a candidate as in Section 4,
testing the new terminal criterion rather than sizes and omitting
the numerical bound on triggers. This time solve **each whole
block exactly**. In a triggered block first solve the components
after deletion. Their union is a basis of the original block
because the trigger is not a coloop. Insert the trigger by
replacing the dearest member of its fundamental support if that
improves the basis, ignoring a loop. A scan per block costs
linear total comparisons. Only the cover term remains, and a
large constant b gives the n/96 prediction guarantee. For dual
inputs predict in the original polarity and complement. Minors
of duals are duals of minors. The same repair proves the claim.

This strengthens [flat packing](../structure/FLAT_PACKING.md) for expected
comparisons. Its deterministic conclusion under a line bound
is separate.

## What has been checked

[SealGlue.lean](../../LinearMatroid/SealGlue.lean) proves the binary
gluing step from the exchange test and feasibility of every recursive
plan of directed splits and rank-preserving skips with basis leaves.
It allows different reference bases at every split.

[Seal.lean](../../LinearMatroid/Seal.lean) proves that equal degrees prevent
the decoder from crossing a block boundary, the closing-time and
price inequalities given the local invariants, the geometric charge
for triggers and the final scaled error budget.
[SealForest.lean](../../LinearMatroid/SealForest.lean) completes the forest
argument in §2. Given the two endpoint multisets, acyclicity of both
forests, the block and price conditions and connectivity inside each
true block, `blocks_recovered` identifies the decoded components. [Price search](../prices/PRICE_CHAIN.md#checks-and-formal-scope)
and [repair](../repair/PREDICT.md) have additional partial proofs. The full
algorithm, grouping invariant, counting and probability arguments
are written proofs. The executable theorem in [SplitCorrect](../../LinearMatroid/SplitCorrect.lean)
still concerns the previous O(n log log n) algorithm.

[The small-instance checker](../../scripts/check_seal.py) builds advice by
enumerating orders of three binary examples and the Vámos matroid.
For thresholds 1, 2 and 3 it tries all forests of the indicated
degrees, checks the decoded partition and every crossing price,
then runs 960 searches. Candidate search uses just the publicly
enumerated menu of plans, which is sufficient since it includes the
true plan. In 774 searches the chosen basis differed from the true
one. In 593 the prediction missed at least one winner. The checker
verifies the loss bound with exact child solves by direct scans.
It also checks feasibility and agreement with block-order greedy.
These small thresholds exercise the mechanism, not the asymptotic
choice of parameters.
