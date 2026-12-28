# Live elements across a matroid cut

[Exchange boundaries](../exchanges/EXCHANGE_BOUNDARY.md) give an order-sensitive
variant based on the improving graph at a reference basis.

**[Unordered batch insertion](CIRCUIT_BIRTH.md).** Given the optimum
on U, one summary answers all keep, contract and delete choices on C.
Its expected comparison cost is linear when components on C stay
bounded along the actual U prefixes. [Arbitrary induced graphs](INDUCED_GRAPH.md)
can arise among untouched labels even in planar graphic matroids.

The [open-heap viewpoint](../structure/QUOTIENTS.md) gives a bottom-up algorithm
for every matroid. It also singles out a choice that provably costs
too much even in graphic matroids. These are mathematical arguments
and a [tested prototype](../../scripts/check_boundary.py), with no priority claim
or RAM bound. We charge comparisons of weights only.

[Local order entropy](../entropy/LOCAL_ENTROPY.md) charges interleavings only
on the live labels. Independent uniform orders within k blocks give
O(n + (∑ λ) log k) expected comparisons even with adversarial interleaving.

## 1. One traversal computes both endpoints

Use decreasing greedy with a fixed tie breaker. Let T be a rooted
full binary tree with one ground element per leaf. For the leaf set
A of any subtree, put B = E minus A and let

$$
 Q_A=M/B,\quad L_A=M|A,\quad
 \lambda(A)=r(A)+r(B)-r(E).
$$

Write G for greedy in the common order. The forced, dropped and live
sets at A are

$$
 F_A=G(Q_A),\qquad D_A=A\setminus G(L_A),\qquad
 U_A=G(L_A)\setminus G(Q_A).
$$

For an element x in A, the greedy test for L_A conditions on the
earlier elements of A. That for Q_A conditions also on **all** of B.
Global greedy conditions on just the earlier elements of B. Diminishing
returns gives the inclusions and |U_A| = λ(A). Moreover for a child
C of A, the tests are nested in the order

$$
 G(Q_C)\subseteq G(Q_A)\cap C
 \subseteq G(L_A)\cap C\subseteq G(L_C).
$$

Indeed the conditioning sets decrease from left to right. Thus forced
and dropped decisions persist at every ancestor, including both
endpoint calculations there.

**Algorithm.** Store only U in decreasing order, with F and D unordered.
At a leaf use its single element as the candidate list, with F,D empty.
At an internal node union the children's F sets and their D sets, and
merge the two sorted U lists to obtain P. At either kind of node do the
following, using the inherited F for both scans.

1. Greedily scan P after contracting F. Call the selected subset H.
2. Greedily scan P after contracting F together with B. Call the result J.
3. Return F union J, D union (P minus H), and P filtered to H minus J.

All scans are on the listed elements alone. Contracting the inherited
winners and deleting the inherited losers preserves each endpoint answer
on the other elements. To see this, the original optimum satisfies
both fixings and every competing basis of the minor lifts to a competitor
with the same fixed part. Use lexicographic optimality in the tie-broken
order. Hence F union H and F union J are precisely the upper and lower
greedy bases. This proves the invariant and at the root U is empty.

**Comparison bound.** Each nonroot live list participates in just one
merge. Filtering a sorted list preserves its order. Thus the number of
weight comparisons is at most

$$
                   \sum_{v\ne\mathrm{root}}\lambda(A_v).
$$

This avoids solving two independent recursive problems on each child.
The tree can be chosen entirely from the unweighted matroid. Examples
with linear comparisons include the following.

* Bounded branch-width gives a linear sum immediately. See also the
  different [minor reduction](../structure/MINORS.md).
* Suppose each child of a node of size m has size at most ρm for
  fixed ρ < 1, and every nonroot cut has λ(A) ≤ C |A|^α for fixed
  0 ≤ α < 1. Charge each leaf in A at most C |A|^(α−1).
  The charges along its ancestor path sum to at most
  C/(1−ρ^(1−α)). Thus even unbounded interface sizes are allowed.
* The same proof for any balanced tree gives O(n log n) using λ(A) ≤ |A|.
  Sorting the whole ground set already gives this last bound.

## 2. What the live elements mean

**Graphic.** H before removing J supplies the local maximum forest
after restoring F. For the lower answer contract every connected
component of the outside graph first. The live edges are the difference
between the two forests. For a cycle cut into two nonempty paths,
each side drops just its lightest edge when its endpoints are identified.
The root compares those two edges and discards the lighter. This is a
genuine one-element interface.

For graphs in general the algorithm above can still use too many
comparisons. The [Khanna, Putterman and Song preprint, Theorem 1.1](https://arxiv.org/pdf/2611.31187#page=3)
gives a deterministic linear MST algorithm using weight comparisons.
Its consequence for cographic matroids follows by duality. That result
is independent of the live-list construction.

**Representable, including binary.** Let V_A,V_B be the spans on
the two sides. Then λ(A) is the dimension of W = V_A ∩ V_B.
The forced columns on A project to a basis of V_A/W. Together
with U_A they form a basis of V_A. Consequently

$$
 V_A=\langle F_A\rangle\oplus W,\qquad
 V_B=\langle F_B\rangle\oplus W.
$$

The full space is the direct sum of these two forced spans and W.
After contracting both forced sets, the two live sets project to
**two bases of the same space** W. Their columns retain their original
labels and weights. Over the binary field a change of coordinates
therefore gives a residual matrix $[I\mid P]$ with P invertible.
Without a representation the same two-basis statement follows from
the ranks. For instance F_B spans B modulo A, so G(L_A) union F_B
is a basis, and symmetrically for the other side.

This explains why ordinary meld cannot encode the whole interaction.
For two independent pairs a,b and c,d the cross-parallel classes could
be ac and bd, or ad and bc. The endpoints on either pair are identical
in both instances. The coupling, here just a permutation, matters.

**How hard can the binary coupling be?** Even this residual form
suffices for all binary matroids. Starting from any binary representation
in basis coordinates $[I_r\mid A]$ with s remaining columns, use the
following invertible matrix of order r+s (row blocks r,s and column
blocks s,r).

$$
 P=\begin{pmatrix}A&I_r\\I_s&0\end{pmatrix}.
$$

It sends (x,y) to (Ax+y,x), so is invertible for every rectangular A.
In $[I_{r+s}\mid P]$ contract the last s identity columns and delete
the last r columns of P. This restores the given representation.
The contraction set is independent and the retained old identity
columns span after contraction. Put the contracted columns before
all original elements in the greedy order and the deleted ones after,
ordering dummies by label. The dummy comparisons are free. This is a
single reduction with exactly twice the original number of columns.
A linear solver for arbitrary binary couplings would settle binary
basis optimisation. See [THEORY.md](../../THEORY.md) for another reduction
that works without a representation.

## 3. A barrier even for graphic matroids

Consider a restricted algorithm which builds a full binary partition
tree down to individual labels and determines the **full order** of
the live set at every nonroot node. It can share all comparisons,
choose the tree adaptively and use arbitrary unweighted computation.

**Order barrier.** If every such tree has a nonroot cut with λ ≥ k,
at least log₂(k!) comparisons are required in the worst case, also
for zero-error algorithms in worst-case expectation. Fix the random
coins. At any terminal transcript the algorithm can name k labels
in a particular order. Even if those labels depend on the transcript,
at most n!/k! strict input orders agree. Thus the uniform input has
leaf probabilities at most 1/k! and entropy at least log₂(k!).
The prefix-code bound and averaging over coins prove the claim.

Here is a self-contained family with k linear in the number of edges.
Take N sufficiently large and divisible by 32, and put h=N/32.
There is a simple graph with at most 1025N edges in which every two
disjoint sets of h vertices have an edge between them. Indeed draw
1024N independent uniform ordered pairs with replacement. A fixed pair
of sets is missed with probability at most exp(−2N), and there are at
most 3^N choices. Remove loops and duplicates and add a spanning path.

In any binary edge tree, descend from the root while a child has
graphic rank at least N/4. At the stopping node A both children have
rank below N/4, so N/4 ≤ r(A) < N/2 by subadditivity. No A-component
has more than N/2 vertices. Group entire A-components into sides S,T,
each of size at least N/4, by accumulating until reaching N/4.
Every edge across this partition belongs to B, the complement of A.

The bipartite graph of these crossing edges has a component containing
all but fewer than h vertices on each side. Indeed no union of its
components can split S into two parts of size at least h. Otherwise,
each part would force the T-vertices in the opposite part to number
less than h, contradicting |T| ≥ 8h. Hence one component contains more
than |S|−h vertices of S. If none did, accumulating components to the
first h vertices of S would give such a split, since each component
would then have either fewer than h or between h and |S|−h vertices
of S. The large component also misses fewer than h vertices of T
by the same edge property.

Thus r(B) ≥ N−2h−1 and λ(A) ≥ N/4−2h = 3N/16, linear in the edge
count. This proves an Ω(n log n) barrier on sparse graphic matroids,
hence also binary matroids. It applies only to methods determining
sorted live sets. It does not apply to algorithms retaining unordered
certificates, partial orders, or a different kind of summary.

## 4. An unordered summary can still encode a sort

This is a different restriction. Fix the cut in advance. The first
side sees only its own order and may send an arbitrary message. The
second side gets that message and the outside instance. It may compare
outside elements with one another or with inside elements, but it
cannot ask any further comparison between two inside elements. It
must produce an optimum for every outside instance. All access to
priorities is by comparison. In particular the message cannot evaluate
a delayed internal comparison when the second side calls it.

**Two stars.** Use the simple graph $K_{2,n}$ with hubs u,v and
leaves numbered 1 through n. Write $a_i$ for the weight on edge
$u i$ and $b_i$ for that on $v i$. The cut separates the two stars.
A spanning tree must take at least one edge at every leaf and both
edges at exactly one leaf j. Conversely every such choice is a tree.
For a maximum tree take the heavier edge at each leaf, then take
the other edge at an index maximising

$$
                         \min(a_j,b_j).
$$

This algorithm takes at most 2n−1 comparisons. It learns no global
ordering of either star. Grouping edges by leaf is a good decomposition
for this graph.

**One-way lower bound for the star cut.** Let the a's be any strict
order. For any two distinct indices x,y put $b_x,b_y$ above every a
and all other b's below every a. Fix the relative order within both
outside bands by index. Every comparison involving a b is now determined
by x,y and the labels alone. The unique doubled leaf is whichever of
x,y has the larger a. Thus the same first-side message can answer
every pairwise comparison of the a's. Different permutations must
produce different messages, even if a message has no order fields.

The first side needs at least log₂(n!) comparisons in the worst case.
The same bound holds in worst-case expectation for zero-error
randomisation by fixing the coins on the finite family of test inputs
and averaging over a uniform first-side order. This argument does
not require the algorithm to output the whole tree. Naming the doubled
leaf already suffices.

**What to relax.** For this particular family of outside instances,
allowing one delayed internal comparison suffices after x,y are known.
For arbitrary outside weights the 2n−1 algorithm above still works
when both sides are available. A small message that retains labels
for later comparisons escapes the bound. In the quota algorithm the
six-batch path replacement also retains labels and permits fresh
comparisons in the residual problem. It preserves the answer under
every interleaving without answering every interleaving in advance.

[StarSummary.lean](../../LinearMatroid/StarSummary.lean) proves separation of
all input orders and the deterministic factorial bound for arbitrary
message types in the resulting two-index query problem. The score uses
one value per outside band, since refining that band by a label order
cannot change the unique maximiser. The graph reduction and randomised
extension above are written arguments.

[Deferred comparisons](DEFERRED.md) gives the exact worst-case number
of internal comparisons required after any first-side transcript, for
arbitrary second-star weights.

## 5. Next question

Can one replace each sorted U by a small collection of unordered
certificates and still transport the correct coupling across cuts?
A cut with λ = 1 has just two competing live elements. For larger λ
the residual can contain an arbitrary invertible binary matrix. The
challenge is to discover useful subspaces or weight-dependent cuts
without first learning the complete priority order on either basis.

For the executable check run `python3 -B scripts/check_boundary.py`. The test
compares every node with independent elimination in the opposite
pivot order, including loops, parallel columns and unbalanced trees.
The Python checks concern the traversal in Section 1, independently of the Lean summary bound.
