# How many copies can win after comparisons?

[Probe padding](PILOT_PADDING.md) embeds arbitrary two-basis problems with growing freedom in both orientations, yet every bounded-block forced majority test with q ≥ 3 predicts only a vanishing fraction of labels in expectation.

[Mixed blocks](MIXED_FREEDOM.md) can defeat the binary forest count. On binary matroids, if many labels can reach high thresholds using bounded blocks, disjoint local minima already give many accurate predictions.

The [rigidity examples](PILOT_RIGIDITY.md) have a classical explanation.
More generally we obtain a budget for a presentation that is exact
only on the possible prefixes after comparisons. A later label can
use rank left over from earlier labels, but many such labels cannot
all use the same rank.

One consequence before any comparisons is particularly simple.
Suppose n labels partition into two bases of a **binary** matroid.
Make arbitrary blocks of size at most s, each contained in one of
the two bases. In any exact [block presentation](BLOCK_PILOT.md#result)
with q copies per retained block, at most

    2s(n−1)/⌈q/2⌉

labels can ever reach the majority threshold, on any sample, even
when forced individually into the sample. This holds for the dual
too. For singleton blocks no layout choice is involved. The bound
concerns this way of predicting membership, not the cost of finding
the optimum. It need not be useful at small q.

## A pilot is an extension by copies of whole blocks

Write the objective as g(z) + Σ_B F_B(X ∩ B,z). Give each block
q disjoint replicas, contributing F_B separately to the **same**
hidden minimisation. This defines an ordinary matroid R on the
replicas. Partial minimisation preserves submodularity, and the
visible increments remain zero or one. The first replicas induce
the original presented matroid N. For any X taking all q replicas
of each x in X gives precisely the scaled rank. Hence the greedy
counts on any sample are ordinary greedy on R restricted to sampled
blocks, keeping copies of a label consecutive. The q replicas of
a block can be permuted freely as whole units.

Delete all blockmates of x and their replicas, then keep only first
replicas outside x's block. The q copies of x are now clones in an
extension of N with the blockmates deleted. Their permutations
fix everything else. If their rank is k > 0, choose k independent
ones including the original. Restricting the extension preserves
their symmetry.

The **freedom** of a label is the supremum of the size of an
independent clonal class containing it in an extension. See
[Geelen, Oxley, Vertigan and Whittle, §2](https://www.math.uwaterloo.ca/~jfgeelen/Publications/gf5.pdf#page=5)
for the definition and [Roger Duke's 1981 thesis, Chapters 3–4](https://oro.open.ac.uk/56903/1/354270.pdf)
for its connection to integer polymatroids and the binary formula.
Use freedom zero for loops and infinity for coloops. Other components
can be dropped when computing it, by restricting an extension in
one direction and taking a direct sum in the other.

Consequently **every** pilot count at x is at most

    min(q, freedom of x in N with B(x) − {x} deleted).           (1)

Indeed the rank of the copies alone already bounds their gain
over any earlier set. This also applies to the forced count.

For singleton blocks (1) is sharp for the isolated count at any
one specified x. Choose an extension attaining that many independent
clones, using new copies and keeping all other labels. For a hidden
set of labels z let g(z) be its rank after expanding x to the entire
clonal class if present. Use unit cost for each visible label outside
z. The projected unit rank agrees with N. To see this on X, start
with X as a candidate hidden set. If expanding x increases its rank,
x must be a coloop in X by clone symmetry, so omit x and pay one.
All candidates bound r_N(X) from above. At the singleton x the scaled
minimum is exactly the desired count. This argument makes no claim
of simultaneous attainment at different labels or over other prefixes.

This gives an exact test for universal rigidity with singleton
blocks and q ≥ 2. It holds if and only if every label has freedom
at most one. In that case each set of replicas in R consists of
loops or parallel copies, so every scaled rank equals the original
rank. Otherwise the preceding construction changes a singleton
rank. In particular a connected binary matroid with at least two
labels is rigid for singleton blocks exactly when each single
deletion leaves it connected (count a singleton as connected).

## A forest bound for binary matroids

For nonloop noncoloop x in a binary matroid, Duke's formula gives
the number of connected components left after deleting x from
**its component**. The extensions in the definition can be nonbinary.

Fix a basis I and take blocks B disjoint from I. In the bipartite
fundamental graph at I, deleting B simply deletes those vertices.
The graph components are the matroid components. For instance in
basis coordinates each outsider is supported on its neighbours,
giving a direct sum across graph components, and every edge belongs
to a fundamental circuit joining its ends.

For x in B, (1) therefore counts at most the components after
removing B touched by x. A nonloop x cannot become a coloop here
since I survives. Fix a spanning forest of the original graph.
Every touched component needs a forest edge into B, since it was
connected to x before removal and has no other exit. Thus **each**
x in B has freedom at most the total forest degree of B. Summing
these bounds over blocks costs at most s(n−1), since every forest
edge has just one endpoint outside I. Use the two supplied bases
in turn, proving the opening result.

More generally, if a distribution on bases avoids each entire block
with probability at least p > 0, the bound becomes s(n−1)/(p⌈q/2⌉)
by averaging over I. The distribution is a proof device. In
particular the argument does not assume that splitting a mixed
block into its intersections with two bases preserves pilot counts.

## When only prefix ranks have to agree

Let P be the known cheap-first comparison order. Suppose N agrees
with M on all P-ideals. This is equivalent to agreeing on the greedy
answer for every compatible order, by extending any ideal to a prefix.
Choose an ideal A and a set W of minimal labels outside A. Every
A ∪ Y for Y ⊆ W is an ideal. Hence the slice

    K = (M / A) restricted to W

is also the corresponding slice of N. It may be binary even when N
is not. Let T be the first replicas of A in R. For x in W whose
block misses A, the rank gain of its q copies over T is at most

    k_x = min(q, freedom of x in K after deleting its other blockmates).

Indeed contract T before applying the clone argument. Permuting
the replicas in x's block fixes T. For blocks meeting A this step
can fail. It is valid for them too if **all** replicas of A together
have rank r_M(A), since then we can contract that symmetric set
instead without changing any marginal.

For example this last equality propagates along an ordered partition
into antichains when each slice has k_x ≤ 1 everywhere. Start with
empty A. In the contraction the copies of each label are then
parallel or loops, so adjoining all copies of the next layer adds
just its ordinary rank. This proves the induction. It does not
mean a sparse sample contracted the entire earlier prefix.

### Sharing earlier rank across many tests

Use a fixed presentation, independent of the block coins. Retain
each block with probability 1/q independently. For t between 1 and q
write p_x for the probability that forcing x's block into the sample
gives x at least t wins. Choose any collection of the preceding tests,
one per target x. Different targets can use **different** ideals A_x
and sets W_x. Set U to the union of the A_x. Then

    Σ_x (t − k_x)₊ p_x ≤ q r_M(U).                            (2)

On one ordinary sample consider only targets with k_x < t that
actually reach t. Their accepted replicas are independent. Adjoin
all first replicas of U. The copies of each successful target add
at most k_x over this set by diminishing returns. Thus the sum
of t − k_x over the successful targets is at most r_M(U). A target
succeeds on the ordinary sample with probability p_x/q because its
forced answer ignores its own coin. Take expectations. This argument
does not require that the actual order visits any of the chosen
ideals as prefixes.

If all replicas of U have rank r_M(U) and targets lie outside U,
one may add t Σ_{y∈U} p_y on the left of (2). Include the successful
earlier replicas in the independent set and use all replicas of U
as the common context. For a single rigid window with k_x ≤ 1 and
t > 1 this bounds expected positive predictions in that window by

    (q r_M(A) − t Σ_{y∈A} p_y)/(t−1).

In particular this bounds how many of its true winners can be
identified by positive predictions. One can use any subcollection
of tests in (2), so even a large global union need not hide a
deficient subcollection.

### Why the earlier rank matters

Take k ≥ q cheap coloops A followed by a parallel pair. Suppose
comparisons put all of A before both pair members. The uniform
matroid of rank k+1 on these k+2 labels agrees on all ideals.
Use one shared capacity k+1 for it. In the slice the pair has
freedom one per label, yet if no earlier label is sampled the
first member wins q copies when forced. This example also has
unsaturated A in the replica matroid, so use (2) without the
extra earlier term.

Thus comparisons can defeat global rigidity. Formula (2) limits
what they buy. A construction of useful comparison orders and
presentations for arbitrary matroids remains open.

## Checks

[Lean](../../LinearMatroid/PilotFreedom.lean) proves the conditional
rank packing and threshold arithmetic for different contexts. The
clone reduction, use of Duke's theorem, forest, and expectation
arguments are written proofs. The [checker](../../scripts/check_pilot_freedom.py)
exhausts binary fundamental matrices with three basis elements
and one to three outsiders, testing components and the forest bound
at every marked nonbasis block.
