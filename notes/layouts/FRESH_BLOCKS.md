# Fresh training at every scale gives linear comparisons

[Matching changes](RELEASE_HALL.md) reduces the range hypothesis to an expected loss on a fair colouring of the blocks.

[Hidden vertices](../certificates/EDGE_SAMPLE.md) discovers these partitions under an extra sparsity and fragmentation assumption.

Fix an arbitrary matroid M on n labels, a reference basis B and one
strict cheap-first order, with public tie breaks. A release keeps any
subset of labels free, contracts the other members of B and deletes the
other nonmembers. Lift its optimum by restoring the contracted rows.
Let w(U) be the range of the number of winners in U over all releases.

**Theorem.** Suppose for each integer i ≥ 0 we have a partition into
blocks of size at most

    bᵢ = 2^(2^(2^i))

such that, for every union U of its blocks,

    w(U) ≤ C n 2^(−αi)                                      (1)

for fixed C and **any fixed α > 2**. Then exact optimisation takes
expected O(n) comparisons. Only the partitions and B need be supplied,
and their preparation is extra. They need not be nested. Use a single
block as soon as bᵢ ≥ n. Constants can depend on C and α. No bound
on unrelated minors and no linear representation is needed.

For example bounds Cn/(1+log₂ log₂(2+b))^α at each maximum block
size b suffice. In particular this settles the linear comparison
question under the [shared anchor](SHARED_ANCHOR.md) range hypothesis,
where blocks grow as 16^j and ranges shrink as 4^(−j). Take the
largest j with 16^j ≤ bᵢ. See below for a layout application.

The difficulty was the cost of identifying **external winners**.
One repeated winner may appear in many small requests. In the
[projected pilot](ANCHOR_FILTER.md), even removing competitors in
a zero-range example could create a superlinear list. Here we use
a second, independent sample of blocks after thinning competitors.
Keys which win on this second sample go in a common pool. We pay
only once for each of them at that level.

## One call and one scale

A recursive call is itself a release, on m > 0 remaining labels.
In this section M, B and X denote the current minor, its free rows
and the remaining outsiders. All partitions are intersected with the
current ground. Every further release is an original release, so
(1) still holds with the original n. Forced labels add a constant
to each count. Reversed dual calls use X as basis and have identical
ranges by complementation.

Write F(A,Y) for the **free** greedy winners after releasing the rows
in A and offering outsiders Y ⊆ X. Thus rows outside A are contracted
and the rank is |B ∩ A|. Write F(A) when Y = X. Releasing more rows
preserves free winners, as does deleting other competitors. In
particular every member of F(A) is a true winner. This last statement
uses all outsiders.

At one level with range bound K sample each block independently
with probability p, obtaining a union T. Compute H = F(T).
For each block I the target is to cover

    Zᵢ = F(T ∪ I) − H − I.

These are external winners gained by releasing the rows of I. The
[block coin identity](SHARED_ANCHOR.md#a-conditional-identity) gives

    E Σᵢ |Zᵢ| ≤ K/p.                                         (2)

Here and below the index on Z identifies a block at the current
level. For clarity, for fixed previous release A and fixed outsider
set Y, use a fresh p-sample R of blocks and put D = A ∪ R. Then

    p E Σᵢ |F(D ∪ I,Y) − F(D,Y) − I|
        = E |F(D,Y) − F(A,Y) − R| ≤ K.                       (3)

Indeed each block has |B ∩ (I − A)| new seats. Subtract the gains
inside I from F(A,Y) to F(D ∪ I,Y). This difference ignores I's
coin. Summed over all blocks it gives the sum on the left before
multiplication by p, by cancelling the internal gains already made
at D. Summed over heads it gives the right side. The two lifted
answers have the same forced rows outside R, so the gain there is
at most the range. This works because deleting outsiders outside Y
is a reference release.

## Two training answers and a batch of pilots

Fix H before either new draw. Keep the outsiders H − B permanently. Sample each other outsider
independently at rate q to form Q. Put Y = (H − B) ∪ Q.
**Keep all released original rows**, including training losers.
Deleting unselected outsiders preserves H as the answer on T.

Now draw a fresh independent p-sample R of whole blocks. Set
D = T ∪ R. Compute the second training answer J = F(D,Y).
For every block compute the pilot gains

    Pᵢ = F(D ∪ I,Y) − J,           e = Σᵢ |Pᵢ − I|.

Condition on T and Q before using (3). We get E e ≤ K/p.
Also H ⊆ J and |J − H| ≤ |R|. The fresh sample is crucial.
The offers Y depend on the first sample, so applying (3) to that
sample with Y held fixed would be unjustified.

Each pilot request contracts J as well as the still forced rows.
These contractions are safe by persistence. Its reference basis
is the rows of I outside D, since together with J and the still
forced rows they form the lifted second training basis. Its rank
is at most the block size. Across the level its total number of
misses is at most

    |Q| + e.                                                  (4)

Every new outsider belongs to Q, and in its own block it counts
at most once. Compute the pilots of **all levels in one batch**
using [uneven correction](../batches/LOCAL_CORE_BILL.md).

## Route each external candidate through two tests

For an outsider x outside H write Y+x for Y with x added, whether
or not sampled. Form a common pool and a private list per block.

1. Put J − H in the common pool. For every outsider x outside H
   put x there if it wins F(D,Y+x).
2. For I include the external rows in Pᵢ in its private list.
   For each outsider x outside H and I **absent from the common
   pool**, put x on the list if it wins F(D ∪ I,Y+x).

Every Zᵢ lies in the union of the common pool and its private list.
Indeed release the extra rows and remove other outsiders. Any
desired winner survives when individually offered. A row needs no
restoration and an outsider passes one of the two tests.

Let v be the common size and l the sum of private lengths. Then

    E v ≤ pm/q,                   E l ≤ K/(pq).                (5)

For an outsider the pool test ignores its own coin in Q. So does
the conjunction of failing the pool test and winning the individual
block test. On heads the positives are exactly the outsider gains
in J − H and Pᵢ − I respectively. Rows are counted directly, with
no factor 1/q needed. Apply (3) and E|R| ≤ pm. In particular the
second bound counts repetitions, whereas the common pool is charged
only once.

Run the first tests across all levels by one [group report](../batches/GROUP_REPORT.md),
then the second tests by another. A missing key wins on insertion
precisely when unspanned or cheaper than some member of its fundamental
support in the computed optimum. Compute unspanned cases and existing
membership for free. The supports use the original pilot bases before
extra computational contractions. Groups can depend on the previous
answers. The expected cost is O(m + Σ E(v+l)) over all levels.

## Reusing decisions with unrelated training sets

Process the levels from small to large blocks. Use both polarities.
In the current polarity keep H as certified winners. Inside I let W
be all previously certified winners there outside H, and Z the already
certified global losers there. Contract

    (B − (T ∪ I)) ∪ H ∪ W.

Keep the unresolved internal labels. Add only the candidates
outside I from the two lists, dropping contracted labels. Find the optimum and
certify its internal winners. The opposite polarity certifies losers.

Why does this work even if W would **lose** in the current addition?
Before dropping labels, every free winner is a global winner by
contraction. It also won before contracting W, so all external
winners still free belong to Zᵢ. No deleted internal loser could win.
This proves safety by the [flexible block argument](../cuts/FLEXIBLE_BLOCK.md).

Before contracting W the free rank after contracting H is
rᵢ = |B ∩ (I − T)|. It drops by at most |W|. Therefore old and
new internal certificates outside H together number at least
rᵢ − |Zᵢ| in this block. Since Σ rᵢ + |H| = |B|, the missing
global winners number at most Σ |Zᵢ|. After both directions the
expected unresolved size is at most 2K/p, even when all the
partitions cross. At the one-block level it is zero.

Within a polarity batch these requests at each level by [rank
dispatch](../batches/LOCAL_CORE_BILL.md#a-rank-subroutine).
If u labels were left before this level, the number of distinct
keys is at most u+v+l. The sum of ranks is at most u+Σ |Zᵢ|,
by counting actual internal and external winners. Each rank is
at most the block size. In particular we never multiply v by the
number of requests. Skipping already settled internal members of H
does not require skipping any key in unrelated requests.

## Computing the training answers recursively

All recursive calls are ordinary reference releases. For H, first
offer outsiders independently at rate √p with just the rows of T
released. Recursively solve. Filter all outsiders by individual
insertion. Retain only those passing and solve again with all the
same rows. This preserves H. Use one group report over all levels
for the filter between these two waves. Expected retained count is
at most pm/√p by the own-coin identity, counting sampled winners.
For J directly recurse on the rows of D and outsiders Y. Its
expected size is at most (3p+q)m. The first two calls each have
expected size at most (p+√p)m. Dual releases are implemented by
complementing the answers on their free ground. The pilot and
reconstruction batches use the general comparison subroutines,
without any recursive range hypothesis on their internal minors.

## Summing the comparisons

Choose ε > 0 with 2+4ε < α. In a call start at the least index t
with 2^(αt) ≥ n/m, or the final one-block index if smaller.
At relative level j ≥ 0 use

    Kⱼ = C m 2^(−αj),
    qⱼ = c 2^(−(1+ε)j),         pⱼ = c² 2^(−(1+2ε)j),

where c = 2^(−16) suffices. When t is clipped the only range
needed is zero. Rounding probabilities up to dyadic powers of two
within a factor two is harmless. The uneven correction and rank
dispatch factors at size bᵢ are O(2^((1+ε)i)), since
1+log log(2+bᵢ) = O(2^i) and the remaining iterated logarithm
factors grow slower than 2^(εi). To sum the pilot bill use the
slightly sharper O(2^((1+ε/2)i)) bound throughout.

* All group reports together cost expected O(m). In (5) the two
  geometric decays have exponents ε and α−2−3ε.
* By (4) the expected pilot errors are at most qⱼ m + Kⱼ/pⱼ.
  Both terms decay faster than 2^(−(1+ε/2)j). Reconstruction
  ranks satisfy the same summability using (2) at the current and
  preceding levels, starting with m unresolved labels.
* Hence the nonrecursive bill is O(m 2^((1+ε/2)t)) = O(√(nm)).
  The last inequality uses 1+ε/2 < α/2.

Each of the six recursive calls per level has expected size at
most 4cm 2^(−j/2) before rounding. By Jensen, for child sizes m'
the expected sum of √(nm') is at most

    √(nm) · 12√c / (1−2^(−1/4)) < √(nm)/2.

Even doubling the sizes keeps the multiplier below one. Conditional
on the true order we can draw the tree using mathematical answers
before executing it. Expected total potential is geometric and
every nonempty call costs at least one unit of potential. Thus the
tree is finite almost surely. Executing in dependency order with
fresh coins is exact by induction and costs expected O(n) at the root.

## A layout application without matrices

Use the dyadic tests of [tile pivot](TILE_PIVOT.md) on a layout
with its layout-greedy basis. If the sum of squared test counts at
each level is O(n), exact optimisation takes expected O(n)
comparisons **on arbitrary matroids**. In particular it suffices
that the one prescribed release per level there has linear area.
This does not assume the corresponding bound follows from the
area of the final optimum.

To see this, let k(A,Y) count winning outsiders when rows A and
outsiders Y are released. It is monotone and subadditive separately
in each argument. For Y use persistence on deleting competitors
and count row losses to see monotonicity. For A use reversed
duality, since the outsider gains count exactly the lost rows.
By [release ranges](RELEASE_RANGE.md), w(U) is the sum of the two
oppositely directed cross counts. For U a union of aligned size-b
cells, split each cross rectangle recursively at the dyadic child
boundaries. Within a cell it is empty. At each larger node the
reverse rectangle is zero by the layout basis property, and the
forward one costs at most that node's test. Thus

    w(U) ≤ 2 Σ over node sizes s>b of Σ at size s k
         ≤ O(Σ_{s>b} √((n/s)n)) = O(n/√b)

by Cauchy–Schwarz and geometric summation. This implies (1).
The same proof works for any basis with both directions tested.

## Status

[Lean](../../LinearMatroid/FreshBlocks.lean) proves the individual
two-test cover, private own-coin identity, sampled hit equivalence,
certificate persistence and numerical counts, building on the
[old anchor identity](../../LinearMatroid/SharedAnchor.lean).
The assembly, rank dispatch bounds and recursive expectation
argument are written proofs. The [checker](../../scripts/check_fresh_blocks.py)
uses direct scans on binary and Vámos inputs, enumerating challenger
masks and fresh block masks separately and changing the partitions
between rounds. It checks the new local identities, not asymptotic
cost. Finding suitable partitions cheaply for general inputs is open.
