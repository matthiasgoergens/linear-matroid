# Solving between changes of context

Suppose we already know a strict partial order P of price comparisons
(cheaper first, fixed tie breaking). The matroid M on n labels is arbitrary.
For ideals I,J of P let

    k = max [r(I) + r(J) − r(I ∩ J) − r(I ∪ J)].

A small k can still leave every single prediction of the basis with
[large prefix errors](IDEAL_POLAR.md). We can bypass prediction.

Put the labels at the leaves of a tree of maximum degree three.
Across each edge cut, look for a list of comparisons aᵢ < bᵢ with
all a's on one shore and all b's on the other, such that

    aⱼ < bᵢ is absent whenever j > i.

Let b be the maximum list length over cuts and directions, counting
all transitive comparisons. A cover of the directional relation by b
rectangles suffices for width at most b, since a rectangle contains
at most one diagonal pair. Empty maxima are zero.

**Theorem.** We can find the minimum basis deterministically in

    O(n log₂(2 + k(b+1)))

additional comparisons. More precisely, let C(s) be an available
nondecreasing comparison budget per label for arbitrary matroids of
size at most s. Then the cost is

    O(n (log₂(2+b) + C(max(1,k)))).

The second bound also works in worst-input expectation with Las Vegas
small solvers. All structural computation is free, including searching
for a layout. The first bound follows by sorting in the small solver.
For k = 0 even singleton decisions need no comparisons, by the
two contexts below.

For series-parallel orders use the binary expression tree. At a series
join all of one child precedes all of the other, at a parallel join
there are no cross comparisons. Each subtree has identical relations
to outsiders throughout, so b ≤ 1. The tree can be arbitrarily skewed.
With no initial comparisons b = 0 but k can be n/2, as for the
half-rank uniform matroid. This alone gives no linear general bound.

## Two invariants

Keep the transitive closure on **all** labels, including retired ones.
Retire only labels whose greedy decisions are fixed for every order
consistent with the transcript. Contract retired winners F and delete
retired losers. Write L for the remaining labels and N for this minor.
Every extension on L lifts to a full extension (impose that order on L
and topologically sort). Greedy on N gives exactly the live part of
the full optimum, since bases of N extend by F and the full optimum
obeys all retirements. Equivalently use distinct increasing integer
costs in the chosen order for this argument.

For any current full ideal I, choose an extension starting with I.
Greedy fills the rank of each prefix, hence

    r_M(I) = |I ∩ F| + r_N(I ∩ L).

Lift two live ideals by taking their full downward closures. Intersection
and union have the right traces on L. The four F counts cancel, and
every current full ideal was an original ideal. Thus the live defect
is still at most k. This uses the retirement guarantee.

Second, while we have paid for comparisons only within shores of a
tree cut, its width cannot increase. For each diagonal pair in a new
list take the first original edge crossing that cut on a comparison
path witnessing the pair. A forbidden comparison between the selected
edges would concatenate with the path ends to give a forbidden
comparison in the new list. Restricting to live endpoints is harmless.

## One round

Cut a set D of tree edges. Each component gives a block W of live
labels. All comparisons so far, including this round's, must be
internal to components of this partition. Freeze the live order P'
at the start of the round. For analysis alone imagine seeing the
true order x₁,…,xₘ within W. Write

    Pᵢ = exterior predecessors in P' of any of x₁,…,xᵢ,
    Qᵢ = exterior successors in P' of any of xᵢ,…,xₘ.

Here exterior means L outside W. Start a segment before each strict
growth of Pᵢ from Pᵢ₋₁ and end one after each strict drop to Qᵢ₊₁
from Qᵢ. Use empty endpoint sets and include both ends of W.
If d cut edges touch this component there are at most 2bd changes.
Indeed each growth witnesses a fresh predecessor of xᵢ, absent at
earlier positions. Each drop witnesses a successor of xᵢ absent at
later positions. Group witnesses by the first cut edge on the tree
path from the component to the witness. Each group in each direction
is a triangular list across that edge. Consequently there are at most

    1 + |D| + 4b|D|

segments in total.

For a segment S from i through j, let H be the earlier part of W. Use

    A = H ∪ Pⱼ,                 U = H ∪ ((L outside W) minus Qᵢ).

All of Pⱼ = Pᵢ precedes the first element and all of Qᵢ = Qⱼ follows
the last. In particular A ⊆ U. The four sets A, A ∪ S, U, U ∪ S are
ideals of P'. For A and A ∪ S, exterior predecessors are included by
transitivity and no later W label can precede Pᵢ. For U and U ∪ S
apply the reversed argument to their complements.

Solve on S twice, contracting A or U respectively and restricting to
S. At each x in S the actual cheaper set lies between these contexts
augmented by the same cheaper part of S. Diminishing returns sandwiches
the true bit between the U and A bits. Retire all agreements. The
number left is exactly

    r_N(A ∪ S) − r_N(A) − r_N(U ∪ S) + r_N(U) ≤ k,

using the pair A ∪ S and U. All blocks can do this simultaneously.

## Learning the segments

Use the [selection procedure for changes of unions](../structure/INTERFACE_CORNERS.md).
In an unordered consecutive piece we know the sets before and after
the piece. Compute both unions at both boundaries for free. If neither
changes, stop. Otherwise bisect by deterministic linear comparison
selection and recur, recording changes at singletons. Coalesce the
resulting ordered pieces across unmarked boundaries. This determines
the segments as sets and both contexts for every compatible extension.
The two local solvers likewise certify their outputs for the entire
transcript. The imagined internal order never has to be supplied.

For h changes the work in comparisons is O(m log₂(2+h)). At depth ℓ
at most min(2^ℓ,h) pieces need splitting, each of size at most
⌈m/2^ℓ⌉. After log₂(2+h) levels the remaining costs sum geometrically.

## Coarsen and repeat

Take s = max(1,k), t₀ = s(1+4b), tⱼ = 2^j t₀. For each scale t < n
independently cut at most n/t edges to leave components of at most 2t
labels. Root at a leaf and cut off a residual subtree as soon as it
reaches t labels in postorder. Each cut removes at least t labels,
and two children have fewer than t each before combining. Keep the
root remainder. In round j use the union D of cuts for this and all
larger scales, so |D| ≤ 2n/tⱼ. These partitions coarsen as required.
At the first scale ≥ n use no cuts and solve the one remaining block
exactly (both contexts are empty).

After any nonfinal round at most k(1+(1+4b)|D|) ≤ 3n/2^j labels
survive. Thus round j starts with O(n/2^j) live labels. To sum the
selection cost even at high-degree components, use

    log₂(2+2bd) ≤ log₂(2+2b) + j + O(d/2^j).

The sum of m d over blocks is at most 2tⱼ · 2|D| ≤ 8n.
For each local solve split by median until size ≤ s, solving the
cheap half by restriction and the expensive half by contraction of
the whole cheap half. This is greedy in two parts. There are at most
O(1+j+log₂(2+b)) splitting levels since m ≤ 2tⱼ. Thus the total is

    O(∑ⱼ n 2^(−j) (1+j+log₂(2+b)+C(s))),

as claimed. For randomised solvers use fresh coins conditional on
the instance at each call.

## The examples that defeat prediction

The binary tree in [the lower bound](IDEAL_POLAR.md) is recursively
a series join of left, y, right in parallel with x. Even the connected
graphic variant has constant b. Replace each yᵢ leaf by a small tree
holding yᵢ,bᵢ,zᵢ when present. Across an old cut the y indices in the
subtree form an interval. The original directional comparisons give
one rectangle, and only constantly many extra generating edges cross
because their indices differ by at most two. Transitive closure
preserves this bound by the first-crossing argument. Cuts inside a
gadget have a shore of size at most three. The optional incomparable
padding attaches by a parallel join. Thus all these examples take
linear comparisons, including the one with a single exchange component.

## Formal scope

[IdealBlocks.lean](../../LinearMatroid/IdealBlocks.lean) proves the bit
sandwich for nested cheaper sets, the survivor bound for the two
context solves, and preservation of the defect given greedy witnesses
for full ideals (the minor is extended by loops). It also proves
width monotonicity given the path factorisation and composition laws.
The construction of those witnesses and paths, segmentation, layout
schedule and overall algorithmic bound are written arguments here.
