# Greedy without sorting shuffled packets

[Adaptive product requests](../batches/ADAPTIVE_PRODUCT.md) allow
independent nonidentical keys shared across many successive scans.

[Adaptive requests](../batches/ADAPTIVE_SHUFFLE.md) reuse the same
permutation across many nodes, even at different depths.

[Random prefix minors](PACKET_CONTEXT.md) allow arbitrary dependence
between a uniform packet order and marginally uniform internal orders.

[A random level](../lower-bounds/LEVEL_REPLAY.md) can force Ω(n log* n) comparisons
to learn an order for fresh tests with hindsight matchings.
[Count-based optimisation](SHUFFLE_COUNTS.md) solves every matroid
on that hierarchy in expected linear comparisons, even for arbitrary
sibling permutations.

[One joint forest](../batches/JOINT_FOREST.md) gives O(n log log n + h)
expected comparisons for any batch of unordered bases or submodular
greedy increments with an h-bit description of the joint answer.

Suppose a known rooted tree has the n labels as leaves. At every
internal node uniformly shuffle the children, independently, keeping
each child contiguous. **For every matroid, the expected comparison
cost of finding the optimum is O(n)**, regardless of the degrees,
height or packet sizes. Each internal node can instead have a fixed
known order. The algorithm can be made correct off this support too.

The point is to pay once per child, even if its subtree has a
million leaves. We compute how many winners each child contributes
and recover its entire minor from these counts. We never have
to sort the children. This applies in particular to the independent
shuffles of [recursive packets](PACKET_TREE.md) on arbitrary matroids.

## 1. A submodular comparison bound

On k items take a known normalised submodular set function f, with
no integrality or monotonicity requirement. In the hidden order σ
give each item i its increment x_i = f(P+i) − f(P) over its strict
prefix P. There is a deterministic algorithm, independent of the
prior, returning x on every order with expected comparisons

    O(k + H(x) + log₂(k!) − H(σ)).                             (1)

All structural computation is free. A modular function needs no
comparisons. At the other extreme, strictly concave functions of
cardinality can encode the full sorting permutation in x.

Use the nonnegative submodular slack g(S) = f(S) − x(S), where
x(S) sums increments on S. Nonnegativity follows by scanning just S
and using diminishing returns. Every prefix has zero slack. Zero
sets (tight sets) are closed under unions and intersections.
Say i needs j if every tight set containing i contains j. For
distinct items this implies j precedes i by prefix tightness.

**Removing a singleton.** If f({i}) = f(E) − f(E−i), the marginal
of i is constant by diminishing returns. Output it and remove i.
Conversely, if i has no incident need in either direction, intersect
tight sets containing i but excluding each other item in turn.
This gives the tight singleton. Union tight sets omitting i but
covering each other item to get its tight complement. The marginal
test therefore succeeds. Removing a constant marginal preserves
all needs among remaining items, since adding or removing that
item does not change slack.

**Pivot.** After these removals find the median active item by
linear selection and partition. Recurse on the lighter set by
restriction. Output the pivot increment and contract the lighter
set and pivot for the heavier side. Contracting A means using
f(A ∪ S) − f(A). This computes exactly the greedy increments.

Needs within either recursive call are precisely the original needs
restricted to that call. Indeed for bounding prefixes A ⊆ B the
minor's slack on S ⊆ B−A is g(A ∪ S). Any tight separator T of
two members clips to the tight separator A ∪ (T ∩ B), and every
minor separator lifts. Together with singleton removal this proves
the claim by induction.

## 2. Paying for the active items

For each i with a distinct incident neighbour let d_i be the
distance in original ranks to the nearest such neighbour. A label
still present after the removals has an incident neighbour in its
current buffer, so that buffer spans at least d_i ranks. It need
not contain the original nearest neighbour.

Put L = floor(log₂ k)+1 for k positive, q(d) = floor((L−bits(d))/2)
and Q = Σ q(d_i), omitting isolated labels. At depths 2j and 2j+1
buffers with an item at distance at least k/2^j are disjoint in
rank span at each depth, so at most 2^j qualify per depth. Each
has size at most k/4^j. All such charges sum to O(k). Otherwise
j ≤ 2q(d_i)+1, giving O(k+Q) total work as in
[order entropy](../entropy/ORDER_ENTROPY.md).

Encode σ by first sending x with a prefix code of mean length at
most H(x)+1. The entire need relation is now known. Mark for each
item whether its nearest neighbour is earlier, later or absent,
breaking ties consistently. Use just the direction retaining at
least Q/2 savings. For the earlier direction each marked item
points to the latest distinct item it needs. For later it points
to the earliest distinct item needing it.

Send the incoming multiplicities in unary with terminators in
≤ 2k bits. They determine the arrows. Any other table of choices
from those same known sets with the same multiplicities has the
same sum of destination ranks. The true choices simultaneously
maximise every term (or minimise every term), strictly, so all
choices must agree. Enumeration suffices.

Send absolute ranks in L bits for nonpointing items. For pointing
items send d by q(d) ones, a zero and L−2q(d) bits of value.
Arrows in the one direction are acyclic, so all ranks are recovered
by adding or subtracting offsets along paths. Thus

    H(σ) ≤ H(x) + O(k) + kL − E Q/2.

Since kL ≤ log₂(k!) + O(k), this proves (1). The prior-dependent
code is only an analysis device.

## 3. Recover a child minor from counts alone

At a tree node with incoming matroid N, let f(S) be the rank of
the union of the children indexed by S. Apply (1) comparing fixed
representatives of children. Contiguity makes these the correct
comparisons. The increments x are precisely the counts of greedy
winners by child. For a fixed known order compute x directly.

Enumerate all bases of N with these counts. For each child C
the projections of these bases onto C are **exactly** the bases
of its interval minor (contract earlier siblings, delete later
ones). Indeed the counts saturate every sibling prefix. Hence
the selected earlier elements form a basis of the earlier union,
and independence and size give a basis of the minor in C.
Conversely concatenate arbitrary bases of the interval minors
in sibling order. Each successive union is independent and spans
its prefix by contraction. This proves the equality and gives
the child matroid without knowing sibling order. Recurse, returning
the union of the leaf decisions.

For correctness outside the promised support, verify the final basis in [expected linear comparisons](../../THEORY.md#verification-and-sampling)
and fall back to sorting on failure. This needs no
contiguity check. Fix the verification tape by averaging if a
deterministic tree for the prior is desired.

## 4. Why depth costs nothing extra

More generally allow arbitrary dependence between the shuffles.
At node v of degree k_v let N_v be its true incoming minor and
σ_v the sibling order. Pay

    D_v = log₂(k_v!) − H(σ_v | N_v)

at each shuffled node. The total comparison bound is
O(n + Σ D_v). Only the conditional marginal laws matter. In
particular independent uniform shuffles have D_v = 0 because N_v
is determined by ancestor orders. One can also bound Σ D_v by
the joint entropy deficit by the chain rule in ancestor-first order.

To see this, suppress unary nodes, so Σ k_v ≤ 2n−2. Apply (1)
conditional on N_v. The winner counts sum to its known rank.
Omit a largest child and bound the entropy of the remaining counts
by Σ log₂(1+size(child)) over the others. For parent size m and
largest size h, m+1 ≤ 2^(k_v−1)(h+1). Thus the entropy bound is at most

    Σ_all children log₂(1+size(child)) − log₂(1+m) + k_v−1.

Summed over the tree the internal logarithms cancel. The leaves
contribute n and Σ(k_v−1) = n−1. This proves the claim without
a balance assumption or an entropy charge per leaf per level.

## 5. A separation from hidden projections

Take t names in one uniform permutation σ and replace each by c
consecutive copies in fixed internal order, n = ct. This is a
two-level example. Even with arbitrary hidden variables, exceptional
graphs and reference laws, the [box bound](../entropy/ADAPTIVE_SOURCES.md)
cannot give a linear bill here for c growing slowly, say
c = ceil(√log₂ t).

Partition by copy number. For fixed z let σ_l be the induced order
of the names retained in S in list l. The [suborder counting argument](../entropy/READ_DIVERGENCE.md#a-limitation-for-all-references-satisfying-1)
uses only boxes. With the allowance b_z, after averaging it gives

    D + E b_Z ≥ Σ_l H(σ_l | Z)/r − log₂(t!) − 4n.

Indeed the joint suborders given Z are a function of σ. For each
list, given Z and σ_l, there are at most t!/|σ_l|! ways to fill
in the complete permutation. Therefore

    H(σ_l | Z) ≥ E log₂(|σ_l|!) − I(σ ; Z)
               ≥ (t/h) log₂ t − O(t) − I(σ ; Z).

The last inequality uses singleton coverage and log₂(u!) ≥
u log₂ t − O(t) uniformly for 0 ≤ u ≤ t. If I(σ ; Z) = O(n),
this forces D + E b_Z = Ω(n log n) for fixed h,r. Otherwise the
information term itself can obstruct linearity. This example needs
no special exchange structure of the matroid.

[Lean](../../LinearMatroid/PacketGreedy.lean) verifies tight closure,
clipping, isolation, slack splitting and the tree potential
inequality for natural-valued slack. [Tests](../../scripts/check_packet_greedy.py) check the surviving witnesses and
all child basis families across 5,896 sibling orders on binary and
Vámos examples. The full algorithm, real-valued
extension and coding arguments are written proofs.
