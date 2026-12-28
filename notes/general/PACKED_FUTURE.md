# Pay for the average number of visits in a packing decomposition

[Stopping at a frontier](DISCOUNT_TREES.md) allows a comparison-dependent
stopping rule and bounds the loss before all children are solved.

**Theorem.** For [packing depth](../cuts/PACKING_DEPTH.md#the-obstruction)
h, write H = 1+h. On an n-element matroid there is a deterministic
predictor returning a basis with at most n/96 missed winners in

    O(n H log₂(2H))

weight comparisons. Exact optimisation takes the same expected bound
on each input. This saves a factor of order log H over
[portal decoding](PORTAL_FLOOD.md). Even the maximum depth can be
replaced by an average over labels, as specified below. Structural
searches are free and can be very expensive.

The difficulty with [counting future trees](FUTURE_TREES.md) is that
the old packing algorithm interspersed its searches with local
predictions that could be dependent. A common root basis was needed
to describe an entire tree. Here we keep every split on a face of
the basis polytope by allowing twice the error at low-connectivity
partitions.

## A sharp interleaving bound

Partition the labels into blocks. Let K be the maximum of
r(S)+r(E−S)−r(E) over unions of blocks. For any two strict orders
agreeing within the blocks their minimum bases G,H satisfy

    |G − H| ≤ 2K.

Indeed let k be the connectivity of any cut locally maximal under
moving one block. The [local cut construction](../cuts/LOCAL_CUT.md#local-construction)
gives a common rank-sized prediction determined by the orders within
blocks, missing at most k winners in either order. To recall why,
for each block contract the entire opposite side, restrict to the
block and pool the local winners. The true optimum on each side
after contracting its opposite lies in the pool and in the global
optimum. Together these two optima have size r(E)−k. By local
maximality, each block's pool size plus the corresponding dual
pool size is at most its cardinality. Thus in one polarity the
pool fits the rank. Pad it by public ID and complement if necessary,
reversing both orders in the dual. This same prediction works for
both inputs. Triangle inequality gives the stronger bound 2k.

In particular we may concatenate blocks in **any fixed order**,
contracting preceding blocks and restricting to the current one.
Solving the resulting slices exactly gives a basis within 2K of
the optimum. Each missed local winner adds at most one further miss.

The factor two is sharp asymptotically. Put one disjoint parallel
pair on every edge of the complete graph on b vertices. At each
vertex put its endpoints of the incident pairs into one block.
Connectivity counts crossing pairs, so K = floor(b²/4). Concatenate
the blocks and then reverse their order without changing their
contents. Every pair switches, giving b(b−1)/2 misses. This is a
diameter example. The common prediction can still do better than
either extreme.

## The search tree

Use the levels, cutoff 2048, and two stages of
[the packing construction](PORTAL_FLOOD.md#2-two-splits-at-each-packing-level).
Separate components for free. On a connected node outside level j+1
with allowance j+1, fix a witnessing minor and partition by a public
unweighted rule. The q removals and connectivity K satisfy

    q+K ≤ m/(2048·2^j)

at size m. Take ordered slices in public block order, using the
bound just proved. Each slice has no direct-sum minor of level-j
members U with ∑ 2^(−|U|) > 1, by the witness condition.

Removing q labels costs at most q misses and preserves basis lifting.
Contract a basis of the requested contraction set. Redundant contracted
labels are now loops. Among labels to delete, fix a basis over the
entire surviving set, and delete the others. These extra fixed winners
are independent even over all survivors, so contracting them leaves
the desired survivor ranks unchanged. The output lifts by adding the
fixed winners. Forcing each live nonloop in or noncoloop out changes
the greedy answer by at most one exchange. All these choices are made
without weights.

At each of the next two stages work on connected components. Stage
one tests for a direct-sum minor of 2^j level-j members. Stage two
tests for being at level j. In each stage allow every ordered split
with the following properties.

* Each closed slice is connected, passes the stage test and has
  one marked trigger whose deletion preserves rank.
* All components after that deletion and all final components fail
  the test. These components are the children.

A hidden split exists by inserting outsiders in increasing order at
the optimum and closing precisely when the growing component passes
the test. Before insertion each component failed. Deleting the trigger
restores those components. Initial singleton winners fail both tests.
Recurse after stage two with allowance j. At allowance zero the
components are below 2048 and can be sorted. The unweighted choices
at the removal and partition steps are fixed for the entire counting
argument, including hypothetical continuations.

Call a stage active when its menu contains a split with a trigger.
Otherwise it is an identity step on the connected input and can be
skipped. For the fixed recursion let Vmax be the maximum sum of
active stage sizes in any full legal tree. Set

    B = max(1, ceil(Vmax/n)),    c = ceil(log₂(16B)),    p = 2^(−c).

For n=0 return immediately. This is a maximum over trees of the
**average** number of visits per label, rounded up, and B ≤ 1+2h.
It can be computed by maximising a sum over child states. One may
minimise Vmax over deterministic witness policies by the same
recurrence. Use the chosen policy everywhere. The prediction bound
is O(n B log₂(2B)). For exact repair use a ceiling on B over all
minors and their duals, which is at most 1+2h. A bounded ceiling
therefore suffices for linear comparisons.

For example, take a connected m-label instance of packing depth h
and adjoin hm singleton components. Only the first component needs
active stages, so Vmax ≤ 2hm and B ≤ 2, even for arbitrarily large
h. This illustrates the prediction distinction. The bound on all
minors cannot be inferred from padding.

## Why the tree count still fits

Take P = floor(log₂ C) where C counts full legal continuations.
At fixed steps C is the product of the child counts. At a menu
it is the sum of those products over options. We show P(root) ≤
32cn. The following description may use subprobability masses,
with costs measured by negative binary logs.

Lift any leaf bases. At forced steps the root graph restricted to
each child is its fundamental graph by the removal argument and
ordered slicing. This holds also at active stages by
[the lifting argument](FUTURE_TREES.md#1-the-unweighted-menu).
Build the forest bottom up, adding edges **only at active stages**.
At a fixed step just return the union of the child forests, which
need not span the parent. At leaves return no edges. At active
stages extend to a spanning tree inside each closed block and each
terminal component. The filtered degrees therefore decode these
parts exactly as in [the tree count](FUTURE_TREES.md#2-count-without-paying-for-every-level).
A forced step needs no decoding. Depth means the number of strict
active ancestors.

Send the root basis and the final degrees with unary terminators,
at most 4n bits. For each endpoint occurrence give its depth i with
mass p(1−p)^i. The sum of all recorded depths is at most 2Vmax.
Indeed root the final forest arbitrarily and assign each edge to
its farther endpoint. These endpoints are distinct, and each paid
at least that edge's depth in active visits. Charge both copies
there. The depth cost is at most 2cn+4pVmax. Send a trigger mask
on all labels and the active depth for each trigger by the same
rule. A trigger disappears permanently, so this costs at most
n+cn+2pVmax. These fields identify the unordered triggered blocks
at every visit.

For their order use minimal remaining closed blocks in the crossing
graph. There are no edges between minima, so their projections occur
simultaneously as a direct-sum minor. At stage one each minimum U
contains a level-j summand of size at most |U|/2^j. The no-packing
condition gives Kraft mass at most one for lengths ceil(|U|/2^j).
At stage two there are fewer than 2^j minima by failure of the first
test, so j bits suffice. For j=0 stage two cannot close a block.
These are the order codes of [portal decoding](PORTAL_FLOOD.md),
now applied to known parts. Terminal components come last in fixed
order. For either stage at j there are at most n/(2048·2^j) triggers
since every closed block has |U| ≥ 2048·2^j. Summing the two order
bills gives at most 3n bits. This proves the claimed tree count by unique
decoding. The same trigger bound holds for hidden splits along a
different public traversal.

## One pass and the error budget

Use exactly [the single pass](FUTURE_TREES.md#4-a-single-deterministic-pass)
with b = 131072 c and public minimisation of child potential plus
65536 c times cover size and skips. At a forced step take its sole
option at unit mass. At an active stage use the usual split mass
2^(−1−d) for d equal to the parent potential minus the child sum.
There are at most n/512 active stages, since each such input has
size at least 2048·2^j and the total size per stage at j is ≤ n.

For initial cut positions use one geometric count (1−p)p^k per
inherited chain gap, specifying how many of the ordered cuts land
there. Over all active stages this costs at most cT + 4pVmax, T
the hidden trigger count. Online gap splits still cost ≤ 6n+2T.
Inherit the chain through forced steps too. Patch masks only on
arrival at active stages, starting with a uniform root mask.
Intermediate changes telescope by the triangle inequality along each
surviving path.

Let Q sum q+2K, F sum public covers and skips **plus Q**, R count
true exceptional rows, and X sum hidden potential drops at active
stages. Then

    Q ≤ n/512,     T ≤ n/512,     J ≤ 2F,

where J is the true flip count. The first bound sums twice the
witness allowances. Lifting preserves ranks and forced-step misses
are charged in Q, giving the last bound and at most F final misses.

At fixed steps the potential cannot increase in total because floors
are superadditive. Charge q+2K on both sides of the public choice
inequality there. At active steps the usual inequality applies.
Consequently with A = 65536 c,

    X + A F ≤ P(root) + A(R+T+Q),
    131072 c R ≤ 64cn + X + cJ.

The second line uses the population calculation of
[future trees](FUTURE_TREES.md#6-compare-the-witness-with-the-population)
with the updated header bill above. Substitution gives 96F ≤ n.
This proves the prediction result. Apply [fresh repair](../repair/PREDICT.md)
for exact optimisation. The log factor for arbitrary matroids
remains when B is of order log* n.

## Checks

[PackedFuture.lean](../../LinearMatroid/PackedFuture.lean) proves
the interleaving bound from the common pool in a fitting polarity,
the depth accounting given distinct edge owners, and the final
absorption using the existing telescoping theorem. The construction
of the fitting polarity uses [local cuts](../cuts/LOCAL_CUT.md).
Full tree lifting, menu construction and the comparison algorithm
remain written arguments.

[The finite check](../../scripts/check_packed_future.py) covers all
399,360 combinations of a binary [I₂ | A] presentation on five
labels, partition and input order, comparing against fixed block
concatenation. The 64-block sharpness example gives 2016 misses
with K = 1024.
