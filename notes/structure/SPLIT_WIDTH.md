# Keeping one bit across a cut of an arbitrary matroid

[Exchange routing](PORT_CLOSURE.md) characterises simultaneous exactness
on the actual order, with a matching bound when the test fails.

[Delaying packs and replaying exchanges](DELAY_PACKS.md) gives
deterministic O(n log₂(k+2)) comparisons when each layout edge
separates at most k pairs of any ordered paired minor. This includes
bounded split width and allows unbounded ordinary connectivity.

[Certifying winners from a nearby exchange graph](INTERFACE_CORNERS.md)
gives deterministic linear comparisons for arbitrary matroids within
bounded rank error of a bounded-interface submodular table tree.
The two optimal bases may be disjoint.

[A fixed staircase captures the general comparison problem](STAIRCASE_RATE.md).
Additive rank error d reduces exact optimisation to the comparison
rate on d labels, independently of tree height. Even a slowly growing
allowance can encode arbitrary instances with essentially no loss in
the comparison rate.

[Greedy error under submodular minimisation](../adaptive-tests/PROJECTED_VARIATION.md)
never increases when replacing a local table. This gives several
bits per cut with unrelated groupings on different edges, and an
exact comparison bound for unions of overlapping matroids.

Let A,B partition the labels of a matroid M. Write λ(N) for the sum
of the two side ranks minus total rank in any minor N, with the
partition restricted to that minor. Define the cost of this cut by

    w(A,B) = max over P ⊆ E of min(λ(M|P), λ(M/P)).

Intuitively, only interaction that is large both in the part already
seen **and** in what remains after contracting it is expensive. The
two parts use the same threshold. Taking the maxima separately
would simply recover ordinary connectivity.

**Theorem.** Lay out the labels at vertices of any tree, allowing
empty vertices. Each edge e induces a cut with cost w_e. Suppose
the maximum degree is D, and every minor of M on labels private to
one vertex has a solver costing at most L comparisons per remaining
label in expectation on every order. Then

* One can predict the optimum with at most **Σ_e w_e missed winners**
  in expected O(n (L + log₂(D+2))) comparisons. The prediction has
  the right size and may be dependent. For one edge the worst error
  of this predictor is exactly its cost.
* Suppose the labels are leaves of a subcubic tree and w_e ≤ k on
  every edge. Write H(s) = 1 + log* max(1,s) and
  F(s) = H(s) log₂²(2H(s)). **Exact** minimum basis optimisation
  costs expected O(n F(k+1)) comparisons, linear for bounded k.
  This applies to all minors with their own sizes. The tree may
  be arbitrarily unbalanced. No representation is needed.

All computation other than comparisons is free. Break ties publicly.
These are written results, with parts verified below. The first
result is stronger than simply measuring the largest discrepancy
of two ranks on subsets. Such a discrepancy can be one even with
[disjoint optima](../trees/RANGE_RELEASE.md#why-not-skip-the-low-bands-by-rounding-the-query).

## What the bit means

For P with X = P ∩ A and Y = P ∩ B, abbreviate rank by r. Split
the rank calculation into two alternatives

    low  = r(X) + r(Y),
    high = r(X ∪ B) + r(Y ∪ A) − r(E).

Bit zero leaves the opposite side empty in both calculations.
Bit one fills the opposite side in both. Take the cheaper alternative.
The excesses over r(P) are exactly

    a(P) = λ(M|P),      b(P) = λ(M/P).

The first increases weakly in P, the second decreases weakly.
Connectivity never increases under taking minors. For deletion,
removing one element drops the rank on its side at least as much
as the total rank. For contraction use duality. This also proves
that w is minor monotone. For P in (M/C)\D use P ∪ C in M.
Each of the two tests in the minor is a minor of the corresponding
test in M. Interchanging the tests and complementing P proves dual
invariance of w.

Here is the one-edge algorithm without tables. Get each side's
greedy winners after contracting the other side, and also after
deleting it. Pool the extra winners of the latter solves, keeping
the contracted winners permanently. Each side supplies λ(M) extra
winners. Select the cheapest λ(M) of the pool. Indeed the two
pinned values are respectively the number of restriction winners
in P and λ(M) plus the number of contraction winners in P.
Taking their minimum gives the prefix count of this prescription.
It is a [Higgs lift](QUOTIENTS.md).

The count error min(a,b) starts and ends at zero. It first increases
and then decreases, possibly jumping across the switch. Its total
variation is twice its peak. Each change of one is exactly a wrong
membership bit. Thus we miss precisely the peak number of winners.
Putting a maximising P first proves sharpness.

## Many edges using the original rank everywhere

At each vertex v with private set U_v, and each incident edge e,
let S_ve be the whole ground on the far side. Give e one shared
bit z_e. Use the following proxy rank on P,

    min_z  Σ_v r((P ∩ U_v) ∪ ⋃_{e incident to v, z_e=1} S_ve)
             − r(E) Σ_e z_e.                                  (1)

Deduct each edge cost at just one endpoint. The arguments of a
local rank are disjoint groups and private singleton labels.
Hence the cost is jointly submodular, with unit label increments.
With bits fixed, subtracting the empty private cost gives a minor
on the private labels. The [port tree algorithm](PORT_TREE.md)
therefore applies. The proof below also shows that the global
minimum at the empty input is zero and that total rank is preserved.

Start with every edge of the layout tree collapsed, all labels at
one vertex. Restore edges one at a time, in **any** order. Restoring
e splits one current vertex. Its old rank argument P' consists of
some private labels and whole remote groups set by old bits. Those
groups lie entirely on one side or the other of e. Thus at any
fixed old state the change in total cost is either a(P') or b(P')
from the original cut. This fact alone only bounds the rank error.
The old optimal bit settings can change.

### Why minimising over the other bits preserves the shape of the error

Write f(P,z) for the old joint cost and R(P) for its minimum.
Write u(P,z) = a(P') and v(P,z) = b(P'). The argument P' grows
with P and z, so u increases and v decreases. The two pinned costs
after minimising the old bits are

    U(P) = min_z (f+u)(P,z),     V(P) = min_z (f+v)(P,z).

Then U−R increases and V−R decreases. For P ⊆ Q choose x minimising
f at P and y minimising f+u at Q. Submodularity gives

    U(P) + R(Q)
      ≤ (f+u)(P,x∧y) + f(Q,x∨y)
      ≤ f(P,x) + (f+u)(Q,y) = R(P) + U(Q).

For the other direction choose x minimising f+v at P and y minimising
f at Q. Use f at the meet and f+v at the join. This gives
R(P)+V(Q) ≤ V(P)+R(Q).

Both pinned excesses are nonnegative and their minimum is at most
w_e by testing an old minimiser. At the empty input all bits zero
give zero. At the full input all bits one give r(E), since a tree
has one more vertex than edge. Induction from the unsplit rank
gives equality at both endpoints. Each intermediate minimum is a
matroid rank by partial minimisation and unit increments. Thus along
the true order the same variation argument applies **at each split**.
At most w_e winners change to losers. The triangle inequality proves
the sum bound. Simply bounding rank gaps and summing them without
the monotonicity after minimisation would not prove this result.

## Exact solution on a tree of bounded cost

In a minor prune absent leaves and suppress vertices of degree two.
Every surviving cut is induced by an original one. Root by subdividing
an edge. Take t = 128(k+1). Going bottom up, detach the component
below a node whenever its remaining leaf count reaches t. The root
keeps its final remainder. There are at most n/t cuts, and each
component has fewer than 2t private labels. Contracting these tree
components may create high degree. Keep the branching vertices as
follows to avoid a logarithm in the degree.

In the tree of components, a component with h incident cut edges
can be split further using at most max(0,h−3) extra original edges
so every new component has degree at most three. For h ≥ 4 consider
the minimal subtree joining its h external stubs as leaves. It has
an internal edge separating at least two stubs on either side.
Cut there. Degrees become i+1 and h−i+1 with 2 ≤ i ≤ h−2, decreasing
the total positive excess over three by one. The original degree
sum is twice the initial number of cuts. Thus at most 3n/t edges
are cut overall, including the initial ones.

Use (1) on the resulting subcubic tree. Expected comparison cost
is O(n F(k+1)) by the [general solver](../general/FLOOD.md) on private minors.
There are at most 3nk/t ≤ n/24 missed winners. Use
[fresh prediction and shared repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
for the exact answer, or increase 128 to 512 for the earlier
[n/96 criterion](../repair/PREDICT.md). For either version one can search
for the best tree without inspecting the weights.

More generally the first theorem gives an **absolute** error profile
on all corresponding minors, with at most 2 Σ_e w_e wrong bits.
One can either reuse the tree with restricted private sets, or put
contracted labels first and deleted labels last in the two orders.
This allows [changing resolution](../trees/RESOLUTION.md#two-sided-changes-including-matrix-approximations)
with different trees at different prices.

## What it sees and what it misses

* Ordinary branch-width bounds this parameter since w ≤ λ(M).
  Uniform matroids have w = 0 on **every** cut. Below the rank the
  restriction is free and from the rank onwards the contraction
  consists of loops.
* At a single cut it can beat both [capped merges](CAPPED_MERGE.md)
  simultaneously. On each side put a private uniform U(m,2m) and
  m further labels. The 2m further labels together form a third
  U(m,2m), in direct sum with the private factors. Connectivity is
  m. Only the shared uniform contributes to either test, so w = 0.
  The primal cap can take all 2m shared labels and m private labels
  on one side, missing m winners. The dual has the same example.
  This comparison fixes the cut. Other layouts are allowed.
* Even complete graphs have unbounded minimum width in this test.
  In any subcubic leaf layout of the edges of K_s there is a cut
  with at least a third of the edges on either side (take a centroid
  and its largest branch). Colour by side. Split the **vertices**
  independently and fairly into two groups. For large s one can
  have Ω(s²) edges of each colour inside each group. Each count
  has mean Ω(s²) and variance O(s³), since only incident edge pairs
  can covary. Use Chebyshev and a union bound. Inside each group
  one colour is connected, because the complement of a disconnected
  graph is connected. The other colour has rank Ω(s), since a simple
  graph of rank r has at most r(r+1)/2 edges. Thus both induced
  complete graphs have cut connectivity Ω(s). Put the edges inside
  the first group in P. Contracting P leaves the second complete
  graph intact as a restriction, proving w = Ω(s). This limits
  bounded width as a route to the general conjecture. The graph
  itself admits linear comparisons.

## Why measuring just the actual prefixes fails

There is an order-sensitive version. At each split and each true
prefix take any old minimiser. Maximise min(a(P'),b(P')) over these
**modified** prefixes P' at that split. This smaller bill suffices
by the very same proof. One can also minimise its sum over insertion
orders in hindsight. The predictor (1) is unchanged.

It would be convenient to use just the original prefixes for
every edge. This fails even when every such peak vanishes.
Start with U(3,4) on a,b,c,d, add parallel copies a',b', and read

    a, b, b', c, a', d.

Use a three-vertex path with private groups {b',a'}, {b,c}, {a,d}.
Along the seven prefixes the two penalties at the two end cuts are

    left  (0,2) (0,1) (0,0) (1,0) (1,0) (2,0) (2,0)
    right (0,2) (0,1) (0,1) (0,1) (0,0) (1,0) (2,0).

Either split alone gives the correct basis. At the prefix a,b,b'
the separate choices require the left bit one and the right zero.
They now put b,a',b' at the central vertex, of rank two. The
left term is three, the right term one, and subtracting three
leaves three. The other three settings also give at least three.
The true rank is two. The proxy takes b' instead of c. In direct
sums of copies the error can be linear while all individual peaks
remain zero, by linking copies with zero-connectivity edges.
Thus the order of splits is useful for analysis even though the
algorithm only sees the final tree.

## Checks

[Lean](../../LinearMatroid/SplitWidth.lean) proves the monotone penalties
from rank, preservation under joint minimisation, the pointwise
bound and the exact peak-to-variation identity. The assembly of
the tree, comparison algorithm and examples are written arguments.
[The checker](../../scripts/check_split_width.py) enumerates bit states and all
subsets on 600 small trees, with a dynamic programme over all
orders checking exact per-split variation and the sum bound.
It uses binary, uniform and truncated binary ranks.
