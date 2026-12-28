# How much can we lose by pretending a split is a free product?

A single [staircase approximation](LINE_STAIRCASE.md) with rank error
O(√n) can hide arbitrary binary optimisation. Here is a positive result
using the same scale **locally**. In the fixed layout, bisect the list
of pairs recursively. At each node contract everything earlier and
delete everything later. If every resulting m-pair minor is within
O(√m) of its own staircase on all subset ranks, exact optimisation
takes expected O(n) comparisons. Any fixed exponent below one works.

There is a weaker sufficient condition. Only the extra rank loss at
each split matters. This gives a worst-weight-order result even for
sparsely randomised triangular matrices, proved below.

All costs count comparisons of element weights. Break ties by public
label. Structural work, including exponential searches, is free.
Throughout, the layout is fixed independently of the weight order.

## A split in an arbitrary matroid

Write E = L ⊔ R, q = r(L). Solve the restriction to L and the
contraction by L on R. Pretend the parent is the free product of
these two children. On P = X ⊔ Y with X ⊆ L and Y ⊆ R its rank is

    h(P) = min(r(X) + |Y|, r(L ∪ Y)).
    d = max_P (h(P) − r(P)).

Both terms dominate r(P), with equality of the minimum at E.
The predicted basis keeps all right winners and takes the cheapest
q among the left winners and right losers. This is the two-factor
[anchor compiler](../heaps/ANCHOR_CHAIN.md). Indeed, in any cheap prefix P,

* the upper set of left winners and all right labels has r(X)+|Y| hits,
* the lower set of right winners has r(L ∪ Y)−q hits,
* the prediction therefore has exactly h(P) hits.

The true winners lie between the lower and upper sets by diminishing
returns. Before the pool fills to q the prediction includes every
true winner. Afterwards it adds only true winners. Thus the number
of false positives equals the peak of h(P)−r(P) on the prefixes
(including the empty prefix). It equals the number of missed winners.
Putting a maximising P first shows **d is the exact worst-order loss**.

Changing one left winner for another changes the output by at most
one exchange, by the cheapest-q rule. The same holds on the right.
If the demoted winner enters the chosen pool and the promoted loser
leaves it, the output is unchanged. If just one changes pool membership,
at most one boundary item compensates. If neither is chosen, only the
mandatory winners change. Consequently arbitrary child errors add,
measured in missed winners at equal cardinality.

### A structural witness

The defect d is the largest k for which some minor consists of k
left coloops and k right loops. For the forward implication extend
a basis of X to a basis C of P using elements of Y. Contract C.
There are r(X)+|Y|−r(P) loops in Y outside C and remaining left rank
r(L ∪ Y)−r(P). Keep d loops and d independent left labels alone.
Conversely let C be the contracted set in such a witness and take
P to be C together with the k loops. Then r(P)=r(C), the first term
in h is at least r(C)+k, and the independent left labels give the
same lower bound for the second.

Equivalently, maximise over all bases the side of an empty square
in the fundamental exchange graph between left basis members and
right outsiders. Extend a basis of C together with the independent
left labels to a basis. No chosen loop can replace one of those left
labels. Conversely contract the rest of a witnessing basis and delete
all other outsiders. This also explains why taking minors cannot
increase d and dualising reverses the two sides.

## Recursive use without paying for every level

Build any ordered binary tree by the same restriction and contraction
rule. Write n_v for a node's size and d_v for its defect. A frontier
keeps the local matroids there exact and replaces every split above
it by a free product. By the previous exchange bound and the triangle
inequality the resulting matroid differs from the true optimum in at
most twice the sum of replaced defects in membership bits. The bound
still holds on **every corresponding minor**. Put contractions first
and deletions last in both scans, then restrict the answer to live
labels. On minors use bits because the two ranks can differ.

A frontier costs just one nested solve beyond its local solves.
Expanding the binary rank formula gives the minimum over blocks
of the total full ranks of earlier factors plus the local rank of
the query in this block plus the number of query labels later. Hence
parenthesisation is immaterial. Apply the [compiler](../heaps/ANCHOR_CHAIN.md)
once to all frontier factors. Insert each factor's losers, cap at
the sum of preceding factor ranks, then insert its winners.

Even on a minor this overhead is linear in the **live** size. In each
factor the contraction and deletion parts have known local decisions
using arbitrary public orders within those parts. The middle decisions
come from its corresponding minor. Build the compiled nested matroid
on all labels using these decisions, then take its corresponding minor
before solving. This works for the actual extended order, which is
all the compiler needs. Restricting a chain of quotas preserves the
chain, and contracting an independent set subtracts its counts from
the quotas. For general contractions use a basis and delete the rest.

### Comparison bound

Let a(t) ≥ 1 be a nondecreasing per-label comparison rate for exact
optimisation on up to t labels, with uniform constants. Sorting gives
1+⌈log₂ t⌉. The [general bound](../general/FLOOD.md) gives H log₂²(2H) for
H = 1 + log* t. Put W(a) = a · 2^√(32 log₂ a). Then the expected
comparison cost on every order is

    O(n + ∑_v d_v W(a(n_v))).

The same budget covers any one minor, charging the original n and
tree. For clarity, take singleton leaves, or constant-size leaves
solved directly. At repair depth j use c_j = 2^(j(j−1)/2). Stop at
the first node with a(n_v) ≤ c_j or at a leaf. The prediction costs
O(c_j) per live label with at most k_j = 2∑_{a(n_v)>c_j} d_v wrong
bits per call. Apply [two-sided repair](../trees/RESOLUTION.md#two-sided-changes-including-matrix-approximations)
with p = 2^(−j−2). For expected total live size V_j at that depth,

    V_{j+1} ≤ 2p V_j + 2 · 4^j k_j / p,
    2 c_{j+1} V_{j+1} ≤ c_j V_j + c_j 2^(4j+4) k_j.

Stop when the root qualifies. Summing absorbs all but the starting
volume on the right. For each node its charges grow at least
geometrically until its last omission, when c_j < a(n_v) and
j ≤ 1 + √(2 log₂ a(n_v)). This gives W up to a constant.

If both children have size at most ρ n_v for fixed ρ < 1 and
d_v = O(n_v^α) for fixed α < 1, sorting alone suffices. Spread each
charge uniformly over its labels. W(1+⌈log₂ t⌉) = t^o(1), so each
label pays a convergent geometric sum going up the tree.

For the opening claim, the staircase itself is a free product across
any cut between pairs. Its rank counts at most i labels from the
first i pairs plus everything later, minimised over i including zero.
If a node is within e in rank of any matroid splitting exactly there,
each term defining h changes by at most e, so d_v ≤ 2e. For one-sided
approximation from below even e suffices. No representation is needed.

## Random triangular matrices, adversarial weights

Take s = 2^b pairs over a finite field represented by [I | A], where
A is unit upper triangular. Pair the two columns of index i. At each
dyadic interval the local representation simply uses the corresponding
diagonal submatrix, since the earlier pairs span the earlier coordinates.

For m = 2^j, j ≥ 1, assign the top-right rectangle of each m-pair
node a parameter 0 < p_m ≤ 1/2. Suppose each entry there, conditional
on all other entries, has no atom larger than 1−p_m (almost surely).
These rectangles partition the strict upper triangle. Assume eventually

    m p_m ≥ c j² (1+log₂ j)^(2+ε)

for fixed c, ε > 0. With probability at least 1−exp(−Ω(√s)) over
the matrix, **every weight order** admits the same algorithm with
expected O(s) comparisons, also for any one minor in the original
budget. Only algorithm coins enter that expectation. This includes
independent fair binary entries. It also includes starting with any
fixed binary triangle and independently flipping each entry with the
indicated probability. At the displayed threshold the expected number
of flips per row is polylogarithmic. The resulting problem is on the
perturbed matrix. No transfer back to the initial instance is implied.

### One rectangle

Fix a node of m pairs. Reveal everything except its top-right
rectangle. Fix selected left and right labels X,Y. Let x and a be
their respective child ranks and put u = m/2−x, v = |Y|−a.
Take the kernel of the right child's selected columns and map its
coefficient vectors through the top parts of those columns, modulo
the left span of X. Call this map T. The projection of the full span
to the bottom coordinates has dimension a and its kernel has
dimension x + rank T. Consequently

    r(X ∪ Y) = x + a + rank T,
    h(X ∪ Y) − r(X ∪ Y) = min(u,v) − rank T.

Projection of that v-dimensional coefficient kernel onto coordinates
of selected A-columns is injective since the right identity columns
are independent. The quotient on the left is surjective. In matrix
notation T = P B Q for the unrevealed rectangle B, with P of full
row rank u and Q of full column rank v. Choose invertible pivot
columns and rows respectively. Reveal everything else. Up to invertible
basis changes T is the remaining u by v subrectangle plus a known
matrix. The conditional atom bound survives partial revelation by
averaging.

For integer D ≥ 1 put k = min(u,v)−D. If k < 0 the event of a gap
at least D is impossible. Otherwise rank at most k means some k rows
span all rows. For a fixed choice expose those rows. Each other row
is determined inside their span by at most k suitably chosen coordinates.
Reveal those coordinates, then test the forced entries one by one.
At least (u−k)(v−k) ≥ D² successes are needed. Union over at most
2^u row choices and 2^(2m) label selections to obtain

    Pr[d_v ≥ D | outside B] ≤ 2^(3m) exp(−p_m D²).

### All scales in one draw

Call a node bad if its defect reaches ⌈3√(m/p_m)⌉. Its conditional
probability is at most exp(−6m). At a fixed scale the rectangles
belong to disjoint nodes, so the same conditioning bound multiplies
for any h specified bad nodes. With h = ⌈s/m²⌉ the probability that
at least h are bad is at most

    (e m exp(−6m))^h ≤ exp(−4mh).

Since mh ≥ max(m,s/m), a union over scales gives the claimed tail.
Outside that event, the total defect at scale m is at most

    2s/m + 3s/√(m p_m),

using the trivial 2m bound at the fewer than s/m² bad nodes.
For the general rate above W(a(2m)) = (1+log₂ j)^o(1) as j grows.
Thus the weighted sum converges after division by s, by comparison
with ∑ 1/(j (1+log₂ j)^(1+ε/2)) for large j. Using only sorting
instead, W(a(2m)) = j^(1+o(1)) and m p_m ≥ c j^(4+ε) suffices.

## Checks and scope

[Lean](../../LinearMatroid/FreeMerge.lean) proves the two stream bounds,
prefix counts, exact peak loss, additive stability and the arithmetic
of the transfer formula. [Resolution](../../LinearMatroid/Resolution.lean)
checks the scaled recurrence. The structural witness, compiler
application, linear algebra and probability arguments here are written
proofs. Run `python3 -B scripts/check_free_merge.py` for subset-chain checks on
Vámos and 300 small binary instances, plus 100 triangular matrix tests.
