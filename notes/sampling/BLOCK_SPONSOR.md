# One sample certifies a common set of decisions for later releases

[Fresh training](../layouts/FRESH_BLOCKS.md) uses independent samples at each scale to obtain a linear comparison theorem on arbitrary matroids with small release ranges.

Take any matroid with reference basis B, partition its labels into
blocks, and minimise in a fixed strict order. Call B the rows and
the remaining labels X the challengers. Releasing V means contracting
B − V and deleting X − V. Keep just the free winners in the answer.

Sample whole blocks independently with probability p > 0. Write S
for the sample, identifying a set of block indices with its labels.
We can classify labels as winners, losers or unresolved so that

* for **every** later release of whole blocks containing S, every
  classified label present has its stated membership,
* the expected size of the **common** unresolved set is at most
  (E k(S) + E k(complement of S))/p.

Here k(S) counts winning challengers in the test releasing just
the rows of S and challengers outside S. For fair coins the bound
is **4K**, where K is the [mean cut cost](../cuts/RELEASE_CONTEXT.md).
All claims hold for arbitrary matroids. The later releases may
be chosen after seeing the sample and all the comparisons.

This complements the direct sum prediction for every release.
We require a common sampled core in exchange for identifying the
actual exceptions to certification. In particular the full instance
is reduced to one ordinary minor on the unresolved labels. For
different releases the minor can change, but its labels always
come from this same set.

## Train once, then add one block at a time

Write F(S) for the free optimum with the rows of S released and
**all** challengers available. It has |B ∩ S| members. Define

    Cᵢ = i ∩ F(S ∪ {i}),           C = union of the Cᵢ,
    a(S) = |F(S) − S|,            h(S) = rank − |C|.

Here i on the left of an intersection means the whole block.
Compute F(S) once and use the additions below for unsampled blocks.
For sampled ones simply read the training answer.

Every member of Cᵢ wins whenever it is present and all rows of
S and i are released. Indeed its greedy test has fewer forced
predecessors and at most the same cheaper competitors. Hence C
is a subset of the full optimum G. Repeat in the reversed dual
with the **same** sample to certify losers. The dual of a release
is the corresponding release at reference X. Thus a certified
loser in i only needs the challengers of S and i released, together
with that label. The two classifications cannot conflict.

## Exact accounting

For each unsampled i put Nᵢ = F(S ∪ {i}) − F(S).
Releasing more rows preserves every free winner by the predecessor
test, so |Nᵢ| = |B ∩ i|. All of F(S) is in C, even its winners
outside S. The extra certified winners are exactly the disjoint
sets Nᵢ ∩ i. Consequently

    h(S) = Σ unsampled i |Nᵢ − i|,         p E h(S) = E a(S).    (1)

For the second identity Cᵢ ignores the coin of i. The portion
of C on sampled blocks is exactly F(S) ∩ S. Taking expectations
gives p E|C| = p rank − E a(S). Equivalently, apply the same coin
argument to the missing winners |(G ∩ i) − Cᵢ|. The external
winners counted by a(S) still win when internal challengers are
deleted, hence a(S) ≤ k(S). In the dual the bound is k(complement
of S), by complementation of the two cross-only answers. The
unresolved count is exactly h(S) plus its dual version.

The distinction between a and k matters. In a uniform matroid
of rank q on q pairs, one row and one challenger each, put the
sampled blocks’ challengers first, then all other challengers,
then all rows, for one particular nonempty proper sample. Here
a = 0 but k is the smaller side size. This is a pointwise example,
not a choice of prices made during the algorithm.

## Computing the additions without scanning every external list

For i outside S contract the rows outside S and i, then contract
F(S). This is legal because the latter winners persist in the
enlarged release. Keep every remaining label for the exact
request. Its rank is |B ∩ i| and its answer is Nᵢ.

For a prediction restrict this minor to **i − F(S) only**.
Its rows B ∩ i already form a basis, since together with the
contractions they give the lifted training basis. Solve this small
restriction. It contains every member of Nᵢ ∩ i in its answer.
The miss count is therefore exactly |Nᵢ − i|. In particular the
sum of all prediction misses is exactly the number h(S) of full
winners that this method leaves uncertified.

Repair every addition together by [uneven batch correction](../batches/LOCAL_CORE_BILL.md).
For maximum block size b, set

    H(t) = 1 + log* max(2,t),     L(t) = H(t) log₂²(2H(t)),
    R(b) = (1 + log₂ log₂(2+b)) L(b),    P(n) = L(n) log₂(2H(n)).

Beyond the two training solves, the expected comparison cost is

    O(n L(b) + R(b) E u),

where u is the common unresolved size. The local restrictions are
disjoint within each orientation, so [FLOOD](../general/FLOOD.md) pays the
first term. [Joint repair](../general/KEY_SEAL.md) also allows replacing R(b)
by P(n). The cost of a final solve on those u labels is extra.

For example the two training solves together cost expected
O(n + pn P(n)) by [single prediction repair](../repair/REPAIR_FRONTIER.md)
with empty masks. Another option for fair coins costs
O(n L(b) + P(n) K) in expectation. Build an independent
[release context](../cuts/RELEASE_CONTEXT.md), paying O(n + P(n) K)
for its cut by repair from the rows. Evaluate its local predictions
on both training releases in the primal, then repair them and
complement the second. The uniform error guarantee applies to both.
This gives linear preprocessing for bounded b and K = O(n/P(n)).
Under these conditions the full answer also costs linear comparisons.

## Layout application and the remaining difficulty

For q consecutive blocks of a layout with layout-greedy basis B,
every colour cut with area at most D has k ≤ √((q−1)D) by
[boundary charging](../cuts/COLOUR_POOL.md#paying-for-the-probes-by-movement).
Thus fair training leaves at most 4√((q−1)D) expected unresolved
labels if D bounds all block-colour releases. The bound also works
with their mean area by concavity. This argument uses no matrix.

It does not yet replace [tile completion](../layouts/TILE_PIVOT.md).
At a coarser scale one would like to pay only for unresolved
labels. A new training release offers all challengers while
holding back some rows. It can therefore expose a previously
certified winning challenger without releasing its own block's
rows. The certificate need not apply. For instance in a parallel
pair the cheaper challenger wins in the full release, but becomes
a loop if the row is forced. The common unresolved bound applies
to the stated family of later queries.

[Lean](../../LinearMatroid/BlockSponsor.lean) checks the rank-based
persistence rule and the biased sampling identity for a sum of
block payoffs insensitive to their own coins. The application
to the counts, duality and algorithm are written proofs.
The [test](../../scripts/check_block_sponsor.py) enumerates all samples and all
later releases on small binary and Vámos inputs, checks the
directional certificates even for partial blocks, and checks (1)
with exact integer weights for p = 1/4.

[A shared anchor](../layouts/SHARED_ANCHOR.md) lets one pair of training answers
serve every level of a hierarchy. This gives a reduction to short
external lists, with a counterexample to one way of finding them.
