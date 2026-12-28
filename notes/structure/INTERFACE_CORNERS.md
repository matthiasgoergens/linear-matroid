# Certifying winners using a nearby matroid's exchange graph

[Delaying packs and replaying exchanges](DELAY_PACKS.md) gives
deterministic O(n log₂(k+2)) comparisons when each layout edge
separates at most k pairs of any ordered paired minor. This includes
bounded split width and allows unbounded ordinary connectivity.

Suppose we can solve J and its ranks approximate those of the target
M. The two cheapest bases can be disjoint even with pointwise error
one. Nevertheless we can use **who could replace whom in J** to
certify a large part of the answer in M.

## Result

On the same n labels put

    d = max_X (r_M(X) − r_J(X)) − min_X (r_M(X) − r_J(X)).

Suppose J has a [submodular table tree](TABLE_RANK.md) of maximum
degree three, at most one label per vertex, and at most b bits per
edge. M is arbitrary. There is an exact algorithm using

    O(n (log₂(b+2) + C(d+1)))

weight comparisons. C(t) is the worst per-label cost of optimising
arbitrary matroids on at most t labels. The theorem holds separately
for deterministic worst case and Las Vegas worst-input expected cost.
Only weight comparisons are charged, with public tie breaking.

In particular **bounded rank error around any bounded-interface tree
gives deterministic linear comparisons**. Sorting gives deterministic
O(n log₂(b+d+2)). For the expected version one can substitute the
[general rate](../general/FLOOD.md) evaluated at d+1. Even with constant b, the
dependence on C cannot simply be ignored. The [staircase construction](STAIRCASE_RATE.md)
already needs rate Ω(C(d)) in the expected version. A staircase is a
path of quota gates.

This includes arbitrary alternations of [selective melds](../heaps/SELECTIVE_MELD.md),
free products, direct sums, caps and promotions above single labels.
The tree describes only the proxy. The actual ranks need not obey
any of its gates. The bound is independent of depth.

## One pass

Orient M to have rank at least n/2, switching both matroids to their
duals and reversing the order if needed. Solve J for its cheapest
basis G. An edge w → y means w ∈ G, y ∉ G, and G−w+y is a basis
of J. In particular w is cheaper than y. No price comparisons are
needed to form this graph.

Call X tight if r_J(X) = |X ∩ G|. Equivalently every outsider in X
has all its exchange neighbours in X, since those neighbours are
its fundamental circuit with the outsider removed. In particular
every cheap prefix is tight.

Partition the labels into blocks. Fix a block A. As its labels pass
in cheap order, keep track of the following set for a local prefix P,

    B(P) = {y outside A : some w in (G ∩ A) − P has w → y}.

Cut **after** every local label whose passage strictly shrinks B.
The rest of the algorithm only needs the resulting ordered segments,
with no order within one segment. For a segment S following P set

    H = P ∪ ((E − A) − B(P)).

Solve M contracted by H and restricted to S. Mark every winner.

**Safety.** Before any x in S, every cheaper external label belongs
to H. Indeed B has not changed before x, so each excluded y still
has a neighbour w in A no cheaper than x, implying x ≤ w < y in
weight order. Every earlier local label is in P or earlier in S.
Thus the local solve sees a superset of the actual predecessors of
x. By diminishing returns each mark wins in M. This also explains
why a cut comes after the triggering label.

**Progress.** Both H and H ∪ S are tight in J. For an exterior
outsider in H every local prerequisite is already in P. For a local
outsider in either set every local prerequisite precedes it.
Exterior winners are all present. Hence

    marks on S = r_M(H ∪ S) − r_M(H)
               ≥ r_J(H ∪ S) − r_J(H) − d
               = |S ∩ G| − d.

With s nonempty segments the total is at least r_M(E)−(s+1)d.
The sets H can overlap arbitrarily. The marks are disjoint because
the segments are. We never assume the marks belong to G.

For example take J rank one on each of two pairs {a,b},{c,d} in
direct sum, with order a,b,c,d. Let M instead have pairs {a,c}
and {b,d}. Using one block, the solve certifies a,b although J
selected a,c. Smaller blocks trade some certifications for cheaper
local solves.

## Why there are few cuts

For a block separated by h interface bits, its outgoing exchange
edges are a union of at most h complete bipartite graphs.

To prove this, take the joint table objective on label and hidden
bits, subtracting |X ∩ G|. Its minimisers project precisely to the
tight sets. They are closed under meet and join by submodularity.
For each edge w → y from inside to outside, every joint minimiser
containing y contains w. The converse criterion for an edge also
holds. If the exchange is absent, take y and its circuit neighbours
as a tight set omitting w.

Let U be the least minimiser containing y and V the greatest omitting
w. Both exist because E and the empty set are tight. If U's boundary
bits were contained in V's, U and U ∩ V would agree on the boundary.
Glue the exterior of U to the interior of U ∩ V. This is still a
minimiser, since the two opposite splices have the same combined
cost as the originals and neither can beat the minimum. It contains
y and omits w, a contradiction.

Consequently some boundary bit i satisfies both implications

    y present  ⇒  i set  ⇒  w present

on all minimisers. All such y and w for one bit form a rectangle
of exchange edges. These rectangles cover the crossing edges.
Each disappears from the blocked union when its last local winner
passes. Thus there are at most h strict changes, even though the
exchange graph may be dense.

## Finding the changes without sorting

More generally suppose the blocked union can shrink strictly at
most h times. Bisect the block by weight using linear selection.
For each half, compare its two endpoint blocked sets by free graph
operations. If they agree, skip the whole half. Otherwise recurse,
recording the responsible label when a singleton is reached.
Concatenate in order and coalesce across all unmarked boundaries.
This finds the exact segments. At depth j there are at most
min(2^j,h) active pieces, each of size at most ⌈|A|/2^j⌉. Through
the first log₂(h+1) levels charge full volume, then a geometric
tail. This costs O(|A| log₂(h+2)).

An equivalent graph bound is the maximum length of a sequence of
local winners, each with an exterior neighbour absent from the
neighbourhoods of all preceding winners. Read the changes backwards.
Conversely such a sequence gives that many changes by placing it
in reverse at the end of the local winner order. This criterion
does not require a table representation.

## Budget and recursion

Use t = 32(3b+1)(d+1). If n < 2t solve directly. Otherwise use the
[subcubic cutting argument](SPLIT_WIDTH.md#exact-solution-on-a-tree-of-bounded-cost)
with threshold t, rooting at a leaf and counting each private label
at its own vertex.
Detach bottom up at t live labels. Two residual children below t
and one private label give size below 2t. At most n/t edges were
cut. Split any component with q > 3 external stubs along its
connecting subtree until all have at most three, using q−3 extra
cuts. The degree sum bounds the final cuts by 3n/t. No private
label needs splitting. Thus there are at most 4n/t nonempty blocks
and s ≤ (3b+1)4n/t. In particular (s+1)d ≤ n/4.

Compute G by [interface probes](TABLE_PROBES.md). Segment solves
on fewer than 2t labels cost O(C(d+1)+log₂(b+2)) per label. Indeed
repeatedly bisect by weight until each bucket has at most d+1
labels, then solve each bucket with its predecessors contracted.
The same applies to the direct base case. Fresh coins suffice in
the expected version since the labels within a call have fixed
weights conditional on all earlier decisions.

Contract all marks in both matroids. The answer on the remaining M
minor together with the marks gives the full optimum in the current
orientation, because the marks are a subset of that optimum. Undo
any dualisation on return. The remaining size is at most 3n/4.
The rank oscillation cannot increase under corresponding minors
(restrict the subsets and subtract a constant) or duality (complement
and subtract a constant). Table trees admit these operations by
fixing visible bits or complementing all bits and adding modular
terms. Empty vertices may stay. Summing the geometric volumes proves
the result. For a one-vertex tree solve directly.

## A version without a proxy

The safety argument works with **any** known cheaper-to-dearer arcs
from a proposed set G to its complement. To apply the same cuts use
those arcs in place of exchanges. No independence of G is necessary.
The precise number certified is known *before* committing to the
local solves, by summing r_M(H ∪ S) − r_M(H). Even the bound on d
can be replaced by just the observed shortfall on these particular
pairs of sets. One can choose the partition after seeing the arcs.

This gives a concrete general target. In linear comparisons find
such ordered segments of bounded size with a linear sum of these
rank gains, allowing either polarity. All cross-block detail used
for safety amounts to proofs that certain exterior labels come
later. The tree result supplies these proofs using a different
matroid. A construction for arbitrary matroids is still missing.

## Verification

[Lean](../../LinearMatroid/InterfaceCorners.lean) checks the implication
factorisation given meet and splice. It proves both endpoint closures
from the exchange conditions, certifies each mark from the unchanged
blocked set and proves the segment count using the closed-set rank
identity. The global shrinkage arithmetic is checked too. The tree
decomposition, graph characterisation of tight sets, comparison
algorithm and assembly of the recursion remain written proofs.
[The checker](../../scripts/check_interface_corners.py) tests the segment routine
against direct greedy scans on 12,000 small binary minor and dual
instances. It has the order available to simulate median splits.
It tests the decisions, not comparison complexity.
