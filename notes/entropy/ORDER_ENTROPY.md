# How much randomness does matroid greedy need?

[Coarse thresholds](COARSE_THRESHOLD.md) need randomness only in one
balanced partition and tolerate simultaneous displacement of every label.

**Update.** [Random suborder cuts](SUBORDER_CUT.md) recover this
bound by measuring shared information directly on the order prior.

**Update.** [Hidden mixtures](ANCHOR_INFORMATION.md) extend this result
to KL divergence from arbitrary mixtures of independent key models,
including a bound for adversarial moves.

**Update.** [Bucket advice](BUCKET_ADVICE.md#combining-low-and-high-entropy)
lets us pay entropy at a coarse scale and entropy deficit within
the resulting intervals.

Fix a known matroid M on n labelled elements, n ≥ 1. Let Π be the
strict order of its weights, drawn from any distribution. All logarithms
are binary. Define the entropy deficit

    D = log(n!) − H(Π).

**Theorem.** One deterministic comparison algorithm, independent of the
distribution, finds the minimum basis with expected cost O(n + D).
It is correct on every order. The expectation is over Π alone. The
same bound holds with D replaced by the smaller deficit of a symmetrised
distribution described below. No assertion of priority is intended.

In particular, start with a uniform order. Let an adversary inspect it,
then remove and reinsert up to k labels anywhere. The algorithm still
takes O(n + k log n) expected comparisons. The adversary can know the
algorithm and the matroid, and can choose the moved labels after seeing
the order. Thus even Θ(n/log n) such changes are tolerable.

[Local order entropy](LOCAL_ENTROPY.md) charges interleavings only
on the live labels. Independent uniform orders within k blocks give
O(n + (∑ λ) log k) expected comparisons even with adversarial interleaving.

## The algorithm and the quantity we will encode

Use the [lazy buffer algorithm](../pivots/LAZY_PIVOTS.md) with an exact median
of the **active** labels as pivot, using deterministic linear selection
and partition. At every node delete loops, take and contract coloops,
then split. The lighter side uses restriction. Contract that entire side
and the pivot for the heavier side. The pivot wins iff it raises the
rank of the lighter side. All tests of the unweighted matroid are free.
The algorithm only needs comparisons to find and partition at medians.

Use ranks 1 through n in increasing order. Let B be the optimal basis.
For each nonloop outside B define y(x) as the latest member of B that
can be exchanged for x. For each noncoloop in B use the earliest outsider
exchangeable for x. Put d(x) equal to the positive distance in ranks
from x to y(x). Omit loops and coloops in sums over d.

These are exactly the stopping boundaries of the lazy algorithm.
For an outsider x, the members of B in each prefix preceding x span
that prefix by greedy. A subset of B spans x iff it contains every
basis member of the fundamental circuit of x. Thus the first transition
to spanning x is precisely at y(x). For a basis element apply the same
argument in the dual with the order reversed. Equivalently, insert x
at varying positions in the fixed order of the others. Membership
changes at the same label under complementary greedy decisions.
While x is still active its original y(x) must still be in its buffer,
as proved in [the stopping argument](../pivots/LAZY_PIVOTS.md#an-invisible-stopping-boundary).

Write L = floor(log n)+1, bits(z) = floor(log z)+1 for positive z, and

    q(z) = floor((L − bits(z))/2),      Q = ∑ₓ q(d(x)).

**Deterministic work bound.** The sum V of active buffer sizes over
the entire recursion is at most 8n + 4Q. To see it, group depths 2j
and 2j+1 for j ≥ 0. Call x far at those depths if d(x) ≥ n/2^j.
At any one depth, intervals spanned by different active buffers in
the original order are disjoint. A buffer containing a far label spans
at least n/2^j ranks because it still contains the witness. So at most
2^j buffers qualify. Each has size at most n/2^(2j) by median splitting.
Their combined contribution over the two depths is at most 2n/2^j.
Summing gives 4n.

For a near label d(x) < n/2^j implies bits(d(x)) ≤ L−j, hence
j ≤ 2q(d(x))+1. Such a label contributes at most 4q(d(x))+4
times. Adding gives the claim. The comparison cost is O(V).

## Why an expensive order can be compressed

The encoder sees the order. The solver never needs to know the
encoding or B in advance. Encode an order twice, once in the primal
and once in the reversed dual. Each is a complete description on its
own, so its expected length is at least H(Π).

In the primal send one cell for each label in fixed label order.

* A tag tells whether the label belongs to B.
* A basis label stores its rank. An outside nonloop stores its rank
  minus the rank of its latest exchangeable basis member. A loop stores
  its rank, using predictor zero.

The decoder first recovers the basis ranks and tags. It now knows
all the exchange sets and their latest members, hence all the other
ranks. This avoids needing to encode the identity of a competitor
for each individual label. That identity might otherwise cost log n
bits per label.

To store a cell value z, send q(z) ones followed by a zero and then
z in exactly L−2q(z) bits. Together with its tag this takes L+2−q(z)
bits. It always fits, and parsing exactly n cells gives a prefix code.
In the dual, the complement of B and the reversed ranks play the same
roles. Every critical distance occurs as an offset in one of the two
codes. Savings from any other cells are nonnegative. Thus pointwise

    primal length + dual length ≤ 2n(L+2) − Q.

Taking expectations gives

    E Q ≤ 2[n(L+2) − H(Π)] ≤ 2D + 2(3 + log e)n,

using log(n!) ≥ n log n − n log e. Together with the bound on V this
proves the theorem. It also gives an exponential tail for uniform orders.
If Q ≥ 2[n(L+2) − log(n!) + t], one of the two prefix codes uses at
most log(n!)−t bits. At most a fraction 2^(1−t) of orders can do so.

## Three bridges towards worst-case inputs

**Edits.** If a uniform order U becomes Π after k arbitrary moves,
pad with idle moves. Given Π and the source and destination positions
for every move, one recovers U by undoing them. Thus H(U | Π) is at
most 2k log n, even for randomised edits. This proves the opening
claim. The same proof gives O(n + b) if a b-bit hint recovers U from Π.

**Adversarial choice of the matroid.** Give an adversary a fixed menu
of M₀ matroids on the same labels. After seeing a uniform order it picks
one, and the solver is told which. Conditional on that choice, apply
the theorem for the specified matroid. The average entropy deficit is
the mutual information between order and choice, at most log M₀.
So a menu of 2^O(n) matroids still gives linear expected comparisons.
More generally the expected cost is O(n + D + I(Π;M)) for a joint law
with random matroid M and order Π of marginal deficit D.

**Symmetry.** The active-volume bound is invariant under relabelling by
automorphisms of M. So we may analyse Q after applying a uniform random
automorphism even if the algorithm never does that. For any *fixed*
order the orbit has size |Aut(M)|, since a strict total order has
trivial stabiliser. This gives the deterministic worst-case bound

    O(n + log(n! / |Aut(M)|)).

For example if labels fall into a constant number of types within
which every permutation preserves the matroid, the index is at most
the number of strings of n type names, giving O(n) comparisons.
Many matroids have small automorphism groups. For them this bound
can be as large as sorting. Randomly renaming the whole input, moving
weights and incidences together, preserves all critical distances.

## A limitation of the algorithm

The obstruction can already occur on a **connected graphic matroid**.
Double every edge of a cycle of length n/2. Split the parallel pairs
into p equal bands and prescribe the order of the bands, shuffling
within each uniformly and independently. Take p a power of two
dividing the pair count. This costs at most n log p bits of entropy
deficit. The matroid is connected since any two edges either form
a parallel pair or lie together on a cycle.

The minimum spanning tree takes each pair's lighter edge and drops the
largest of those minima. Except for this one omitted pair, exchanging
the weights within a pair changes the answer. Until a pivot hits its
band, both labels of that pair must stay active in the same buffer.
Indeed, swapping their weights preserves all partitions at pivots
outside that band, so neither membership is forced by the minor.
This reasoning uses the algorithm as stated, ignoring all comparisons
from median selection except the partition and doing no decomposition.

At depth j, earlier pivots have touched at most 2^j−1 bands. For
2^j ≤ p/2 the untouched bands thus contribute at least n/2−2 active
labels. The total volume is Ω(n log p), as is the comparison count
for fresh partition scans. Comparing partners directly and dropping
the largest minimum takes n−1 comparisons. The algorithm's dependence
on entropy deficit can therefore be necessary for this *strategy*.

## Checks and scope

[GapCode.lean](../../LinearMatroid/GapCode.lean) proves the bit length, prefix
property and recovery of the ranks for any fixed predictor satisfying
the one-sided rank condition. [scripts/check_gap_code.py](../../scripts/check_gap_code.py)
checks exchange thresholds against direct prefix closure, and the
deterministic volume bound on 8,640 small binary orders and 63 paired
examples. The matroid argument, entropy inequalities and cost proof
above are written mathematics. These are comparison bounds only.

[What happens under a promise?](ORDER_PROMISES.md) explains why
entropy sensitivity and monotonicity of decision-tree depth alone
do not establish a worst-case linear bound, and isolates a possible
role for the exchange inequalities.
