# One switch per label can still cost a double logarithm

Use the [three-packet reduction and reporting model](SWITCH_TIMES.md).
There are fixed connected binary matroids on N labels, with girth
and cogirth N^(1−o(1)), two public complementary endpoint bases, and
a fixed balanced tree of depth L+1 = Θ(√log N) on the packets, where
the switch times have entropy

    N log₂ L − O(N).

Every key changes once. There are only N changed bits in total.
For the balanced tree the exact expected comparison bound is
Θ(N log log N). The upper bound follows by applying the
[joint forest](../batches/JOINT_FOREST.md) to the L+2 frontier
matroids. The lower bound even survives letting the algorithm choose
any binary interval tree down to packets, charging one answer for
each node in its own slice.

For the fixed tree, a simultaneous εN allowance of early reports
per snapshot drops the information lower bound to

    N log₂(L / (1+εL)) − O(N).                               (1)

On this input law the dependence is attainable up to constants
and an additive linear term. These are bounds for reporting. Either
endpoint alone is public.

## The packets and the two bases

Take vertices x in {0,1}^L in increasing binary order. At each x
put packets U_x then D_x. For every cube edge x < y give U_x and
D_y a shared bundle of t = 2^(L²) coordinate rows. Also give U_x
and D_x a private shared bundle of t rows. Distinct bundles are
disjoint. Each packet has one key per incident coordinate and
its columns are an invertible binary matrix on just those rows.
Hence N = (L+2) 2^L t. All U packets together form one basis and
all D packets the other.

Scan whole packets in reverse public order with independent uniform
permutations inside. At any frontier earlier packets in scan order
span exactly the union of their coordinates. In the current packet
run greedy on the matrix projected to rows not already spanned.
A shared bundle belongs to the D end until the two packets first
separate, then to the U end forever. Consequently U gains rows
monotonically and D loses them monotonically. Dependence over earlier
columns on more rows implies dependence on fewer. Every key therefore
switches exactly once, on **every** internal order and every tree.

The balanced tree splits by successive vertex bits, most significant
first, then separates the two packets per vertex. It balances key
counts through the vertex levels. Its last cuts need only balance
packet counts.

## Choose matrices once

We need greedy on k free rows to agree approximately with taking
the first k keys of the packet. Under independent uniform invertible
matrices, a fixed k-square in one packet has rank deficiency at
least s with probability at most 8·2^(−s). Indeed before conditioning
on invertibility the expected kernel size is below two, by summing
over nonzero vectors. Invertibility of the full matrix has probability
at least 1/4 by the product of successive independence probabilities
(the factors after the first have product at least 1/2).

Require also that the first max(0,k−s) columns on these rows
are independent and the first min(m,k+s) span. The same probability
bound, up to constants, holds for failure of either test. Before
conditioning, union bound over nonzero kernel vectors of the narrow
matrix or left kernel vectors of the wide one. At a clipped endpoint
the test holds automatically after conditioning.

Take s = 8(L+1). Union bound over the 2^(L+1) packets and at most
2^(L+1) subsets of incident bundles per packet. For any fixed internal
orders, with probability 1−2^(−Ω(L)) all free row sets work at once,
using the first k columns in that order. Thus with probability 1−o(1)
over the matrices this succeeds for all but a 2^(−Ω(L)) fraction of
the order law by Markov's inequality. On success each actual winner
set differs from its first-k prediction by at most 2s bits. Only
degree+1 free row sets occur along each packet's path. Summed over
packets and distinct stages the discrepancy is O(sN/t). Repeated
stages are identical. This also bounds the number of keys whose
actual and ideal switch times differ. Even counting every key on
failure, the expected number is o(N/log L), uniformly over adaptive
trees.

Two further properties hold with high probability over the matrices.

* A fixed nonempty sum of columns has probability at most 1/(2^t−1)
  of vanishing. Freeze all but a packet with nonempty coefficients.
  Its contribution is uniform nonzero in at least t dimensions.
  The same argument works for the dual. Indeed a dual representation
  uses the two inverse transposes of the full U and D basis matrices,
  whose combined rows are orthogonal to the original combined rows
  in characteristic two. The union bound over subsets up to
  floor(t/(4 log₂ N)) gives the claimed girth and cogirth.
* Use D as basis. At each incident pair of packets, any two distinct
  U columns have a common D neighbour there with high probability.
  Each projection onto the shared t rows is nonzero except with
  probability at most 2^(1−t). Conditional on nonzero projections,
  the inverse D matrix maps equal projections to the same nonzero
  vector and distinct ones to a uniform independent pair in the
  linear algebra sense. The probability of disjoint supports is
  O((3/4)^t), by conditioning two uniform vectors on independence.
  For the reverse assertion transpose the exchange matrix, which
  interchanges the two roles with independent inverse transposes.
  Union bound over at most N³ tests. Hence within each packet all
  labels are connected and each incident packet pair is joined.
  The packet graph is connected by the private bundles and cube
  edges, proving connectedness of the matroid.

Fix matrices satisfying all three conclusions. No order-dependent
choice of representation is made.

## Counting the change times

At a packet of size m replace each scan by its ideal first-k rule.
The random permutation partitions its labels into ordered groups of
t, one per bundle, in order of changing (reverse the grouping for
D if necessary). On the balanced tree each incident bundle separates
at its own distinct level. Thus the ideal history has entropy

    Σ_packets log₂(m! / (t!)^(m/t)) ≥ N log₂ L − O(N)

by the factorial bounds and convexity of m log m, using mean packet
size t(L+2)/2. To pass from actual to ideal times send the exceptional
key mask and their ideal levels. This costs O(N) bits in expectation.

Given increasing early reports as in (1) of the companion note, let
each key use its first report time. The sum of absolute displacements
from the actual switches equals the sum of excesses over snapshots,
at most εN(L+2). Encode the N nonnegative corrections by composition
rank in at most N log₂(1+ε(L+2))+O(N) bits (pad to a fixed budget
with one extra part). This proves (1) by the binary transcript bound,
conditioning on any independent coins. For the upper bound use the
same grouping of snapshot sizes as in [bisection](SWITCH_TIMES.md).
For each required packet prefix of length k use ordinary
multiselection at k−s and k+s, clipped to the packet. Over all
packets this costs O(N log₂(2+min(L,1/ε))) comparisons. Test the two
rectangular rank conditions above without comparisons. On success
the first group wins in full, only the middle group of at most 2s
keys needs sorting, and the tail loses. Even for every level the
extra cost is O(2^L L s log₂(2s)) = O(N). On failure sort all packets
and use exact greedy. This adds O(N) in expectation since the failure
probability is exponentially small in L and log₂ N = O(L²).
The algorithm is always correct on the packet promise. For exact
reports simply request all levels.

## Even an adaptive interval tree

For each cube edge x < y, look at the first cut separating U_x
from D_y. Write c for the vertex of the first packet on the right,
so x ≤ c ≤ y. Charge the end in the opposite half of their common
dyadic block from c, as in the [cut barrier](../lower-bounds/CUT_BARRIER.md#charge-one-direction-of-each-cube-edge).
At the charged end the most significant bit differing from c is
precisely the edge direction. Thus at most one incident bundle is
charged to a packet at a given split.

Encode the chosen binary tree shape in O(2^L) bits. From the reports
recover the actual switch node of each key. To specify its ideal
switch node on an exceptional key costs O(log L) bits since there
are at most L+1 incident separation nodes. In each packet publicly
order the bundles that separate simultaneously. The ideal change
at that node is an interval of ranks in the internal permutation,
one consecutive group of t per bundle. Send a mask marking the keys
in charged groups. For each such key we now know its bundle and need
only its offset within the t ranks. For each uncharged key send its
whole rank in its packet.

This reconstructs all independent internal permutations. Relative
to Σ log₂(m!) we save log₂(m/t) per charged key up to O(N) rounding
and factorial losses. There are t L 2^(L−1) charged keys. The total
discount from replacing log₂(m/t) by log₂ L is at most O(N) since
m log₂(Lt/m) ≤ O(Lt) per packet. Thus even this adaptive history
needs at least (N/2) log₂ L − O(N) expected comparisons. This permits
arbitrary cuts **between** packets. We require reaching individual
packets and reporting the answers, and make no claim for other goals.

## Verification

[Lean](../../LinearMatroid/SwitchTimes.lean) checks projection
monotonicity, discrepancy arithmetic and rank recovery within a
charged bundle. [CutBarrier](../../LinearMatroid/CutBarrier.lean)
checks the dyadic direction argument. The probabilistic construction
and information bounds are written proofs.
[The checker](../../scripts/check_switch_times.py) tests the simpler
unit-bundle cube without private bundles, using orders with exact
projected prefixes on the balanced tree. It also tests the three-packet
reduction on 1,500 binary instances and checks switch counts and
charges on 200 arbitrary trees with private bundles. The tests do
not verify the asymptotic random matrix estimates.
