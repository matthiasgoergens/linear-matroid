# Local errors survive submodular minimisation without amplification

[Unions with large, overlapping operands](UNION_ROUTES.md) admit
expected linear comparisons for arbitrary mixtures of paving, dual
paving and bounded-size matroids with linear total incidence. The
same holds for rank errors O(s/log₂²(2+s)) from uniform on s labels.

[Joint seeds](../exchanges/JOINT_SEEDS.md) give an exact test for the worst
disagreement of two greedy answers after any comparison transcript.
Lean verifies the hitting set and parallel closure characterisations.

[Scaling matroid unions](UNION_PILOT.md) gives expected O(n + P r/√d)
comparisons for the union of d copies of **any** matroid, with union
rank r, H = 1 + log* n and P = O(H log₂³(2H)). The bound also handles
mixtures, charging each winner according to its assigned type.

[Sampling whole blocks](BLOCK_PILOT.md) permits private competition
and an arbitrary shared submodular cost. It gives linear comparisons
with bounded blocks and O(n/(H³ log₂⁸(2H))) shared bits, H = 1 + log* n.
The repeated-key solver also handles polynomially many copies in H
at the same comparison rate per key as for a single occurrence.

[Scaling capacities on random samples](SCALED_PILOT.md) gives exact
optimisation in expected O(n + P Σ √f) comparisons for directed
networks, summing optimal path loads f on finite arcs only. Here
P = H log₂³(2H), H = 1 + log* n, up to constant factors. This gives
linear comparisons for n/P² job types with arbitrary eligibility.

Two matroids on the same labels disagree on at most k greedy membership
bits in every order. Use either as one ingredient in a larger optimisation
problem. **Can the surrounding problem multiply the error by changing
its own optimum?** For submodular minimisation the answer is no. The
bound even holds separately for new winners and lost winners.

This gives a way to send several bits across each cut of a matroid.
Each edge can choose its own grouping of the labels. We also get a
linear-comparison theorem about unions of many overlapping matroids.
At the end we give a limit on the number of bits one can save.

## 1. A contraction theorem

For a function h on a finite Boolean lattice put

    V(h) = max over increasing chains P₀ ⊆ … ⊆ Pₘ of
           Σᵢ max(0, h(Pᵢ) − h(Pᵢ₋₁)).

Take i from 1 to m. Refining to a complete flag cannot decrease the
sum. For h = r_N − r_M this is exactly the worst number of **new**
winners on changing M to N under a common strict order. Negating h
counts losses. The difference of the two sums is fixed on full
flags, so the same order maximises both. Write D(M,N) = V(h)+V(−h)
for worst Hamming error. The definition also works for arbitrary
integer tables. Adding constants is free.

Let f(X,z) and g(X,z) be submodular in visible and hidden bits jointly.
Let F and G be the minima over all hidden bits z. Then

    V(G − F) ≤ V(g − f).                                      (1)

If g−f = h(u(X,z)) for any increasing map u, the right side can be
replaced by V(h). No constraint on how often an input bit is used.
Only the map carrying the changed term needs to be increasing, and
both total costs must still be submodular.

**Proof.** Put h = g−f. At each joint state take p equal to the
largest positive variation on any chain ending there. Then

    0 ≤ p ≤ V(h),     p and p−h are increasing.

Extend a chain by one step to see both monotonicities. Conversely
these properties imply the variation bound by telescoping.

Use the same auxiliary minimum twice,

    T(X) = min_z (f+p)(X,z) = min_z (g+p−h)(X,z).

Now T−F and T−G are increasing. Indeed for X ⊆ Y take x minimising
f at X and y minimising f+p at Y. Then

    T(X) + F(Y)
        ≤ (f+p)(X,x∩y) + f(Y,x∪y)
        ≤ f(X,x) + (f+p)(Y,y) = F(X) + T(Y).

Repeat with g and p−h. Thus T−F is a potential for G−F because
(T−F)−(G−F) = T−G. It lies between zero and V(h) by minimising
the pointwise bounds. This proves (1). The auxiliary cost f+p can
be non-submodular. Requiring its submodularity would make the
argument considerably more restrictive.

Changes in different terms add by the triangle inequality, or by
adding potentials. In particular if the total difference is a sum
of local differences, it suffices for the two endpoint objectives
to be submodular. Intermediate objectives need not be considered.

## 2. An immediate consequence for matroid union

For matroids Mᵢ on E, a set in their union can be partitioned into
independent sets, one per operand. The union rank at X is

    min_{S ⊆ E} |X − S| + Σᵢ rᵢ(S).                           (2)

Indeed the matroid union rank formula minimises over S ⊆ X, and
intersecting S with X never raises the cost. The first term is
jointly submodular since selecting a label costs less when its
hidden bit is set. Hence

    D(⋁ Mᵢ, ⋁ Nᵢ) ≤ Σᵢ D(Mᵢ,Nᵢ).

The same inequality holds in either direction for V. In particular
a worst-case error on a component before union already pays for
all reassignments of labels between components. This is a statement
about the occupied labels. Assignments themselves can change more.

## 3. Testing a multi-bit cut in isolation

Use a tree with private labels as in [one-bit cuts](../structure/SPLIT_WIDTH.md).
For each edge e independently partition E into q_e groups C_i
and choose integer rewards p_i. On the cut A,B let S be a union
of groups, with reward p(S) the sum of their rewards. Define

    R_e(P) = min_S r((P ∩ A) ∪ (S ∩ B))
                    + r((P ∩ B) ∪ (S ∩ A)) − p(S).             (3)

The empty choice is allowed. Subtract R_e(∅) when using this as a
rank. All visible increments are zero or one, and submodularity
holds since at each endpoint disjoint groups are controlled by bits.
Write d_e = V(R_e−r)+V(r−R_e). It can be computed by subset dynamic
programming without seeing weights. One group with reward r(E) gives
d_e = 2w_e by the one-bit result. Ranks need not agree in general.

**Simultaneous theorem.** Use the messages at all edges. At each
vertex evaluate the original rank on its selected private labels
together with, for each incident edge, the part of that edge's S
lying on the far side. Subtract each reward once, minimise jointly,
and normalise at the empty set. The resulting matroid N satisfies

    D(M,N) ≤ Σ_e d_e.                                         (4)

The same directional bounds hold with the corresponding V costs.
Groups at adjacent edges can cross arbitrarily.

Start with the tree collapsed. Inserting edge e splits one vertex.
At any old bit state its rank argument P' is an increasing function
of the private input and old bits. Each remote group at that vertex
is wholly on one side of the new cut. Minimising just the fresh bits
therefore replaces r(P') by R_e(P'). Equation (1) pays at most d_e
after minimising all old bits. Sum over insertions. Normalising
constants have no effect. This proof uses the whole local variation,
which need not equal twice the highest rank discrepancy.

With at most b incident bits per vertex in total and private minor
solver rate L, the [table algorithm](../structure/PORT_TREE.md) solves N with
expected O(n(L + log₂(b+2))) comparisons. Each fixed-state private
matroid is a minor of M. We use free unweighted computation throughout.

### How to choose rewards without solving a comparison problem

Suppose for this cut alone there is a direct sum J of matroids Jᵢ
on the groups. Set p_i = r_{Jᵢ}(C_i). Then

    d_e ≤ 3D(M,J) + 2 Σᵢ w(Jᵢ; A ∩ C_i, B ∩ C_i).              (5)

First compare M with J. Using J in (3) splits into independent
one-bit problems, giving the second term. Lastly switch the two
occurrences of J in (3) back to M. Their arguments are increasing
so (1) pays at most 2D(M,J). This is why only the **original** rank
appears at the vertices even if neighbouring edges use incompatible
auxiliary matroids.

For instance use the [local cut construction](../cuts/LOCAL_CUT.md) inside
this partition. Let K be the maximum connectivity of a union of groups.
There is a choice of J with D(M,J) ≤ 2K. In the orientation where
the two pools together have size at most the target rank, take the
direct sum of the pool minors, omitting padding. It misses at most K
winners and adds at most K. If working in the dual, dualise the
resulting direct sum back. All these choices are unweighted.

## 4. An exact comparison bound for overlapping operands

Take a common subcubic tree with one leaf per label. Each operand
of (2) may use a different subset of the leaves, extending by loops.
For every tree edge take messages (3) for each operand meeting both
sides in its support. An operand confined to one side needs no
message there. Suppose per edge

    Σᵢ q_{i,e} ≤ b,          Σᵢ d_{i,e} ≤ k.

With H(t) = 1 + log* max(1,t) and L(t) = H(t) log₂²(2H(t)), the
union has an exact solver using expected

    O(n (L(k+1) + log₂(b+2)))

weight comparisons on every input. In particular bounded b,k give
linear comparisons, with no bound on the number of operands.
For single-bit messages the two parameters can be the maximum
number of operands crossing an edge and twice the maximum sum of
their split widths. One operand gives an alternative to (5) using
the exact multi-bit test. No claim of efficient structural work
or recognition is intended.

**Proof.** In any current m-label minor, count only live labels
in the [tree cutting argument](../structure/SPLIT_WIDTH.md#exact-solution-on-a-tree-of-bounded-cost).
Take t = 128(k+1). Cut at most 3m/t original edges so every component
has fewer than 2t live labels and the tree of components is subcubic.
Empty branches can be retained with their component. In detail detach
a subtree when its residual live count first reaches t, then cut
high-degree components further by separating their incident stubs.
This uses the original tree even when many labels have disappeared.

Apply (4) on just these cuts in each original operand. For an operand
use only the minimal subtree containing its support, with the other
labels ignored. By (2) and (1) the union prediction has at most
3mk/t wrong bits. This bound survives the minor since a common order
can put contracted labels first and deleted labels last. Do not
assume that contracting a union is componentwise contraction.

To compute the prediction, combine the tables for all operands at
each component. Introduce the hidden membership bits of S in (2)
locally at their own labels and use them for every occurrence of
that label. Fix the visible contracted inputs to one and deleted
inputs to zero. Minimise out all local hidden membership bits at
each component, leaving only the edge messages and live labels.
The combined cost is submodular, including after these eliminations.
Visible increments remain zero or one by the term |X−S|. With
incident bits fixed, each normalised private problem is consequently
a matroid on fewer than 2t live labels, and [the general solver](../general/FLOOD.md)
costs O(L(k+1)) per label on all its minors. There are at most 3b
incident bits, so the table solver gives the displayed rate. Apply
[fresh prediction and repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors)
since 3k/t < 1/24. The case m=0 needs no comparisons.

## 5. A limit even for partition matroids

On a fixed cut take h independent groups, each U(t,2t) with t
labels on each side. A single bit in (3) amounts to uniform
selection of ht labels since both sides are independent and
spanning. For even h this can miss ht/2 winners by putting half
the groups first. The h group bits of (5) give zero error.

In fact an arbitrary minimum of 2^q separable tables on this cut,

    R(X,Y) = min_z f_z(X) + g_z(Y),

needs q ≥ h for exact rank, and Ω(h) even if its rank error
is at most ht/16 everywhere. Allow arbitrary tables, absorbing
normalisation into one side. For S ⊆ [h] take all left and right
labels in groups S and record one minimising state. If S,T share
a state, use it for the two crossed inputs too. The sum of their
proxy ranks is at most the sum of the two diagonal proxy ranks.
True ranks on the diagonals are t|S| and t|T|, and on both crosses
t|S ∪ T|. For error e this forces

    t |S △ T| ≤ 4e.

At zero error all states are distinct. At e ≤ ht/16 each state
class lies inside a Hamming ball of radius h/4 around one member.
Its size is at most 3^(h/4)(1+1/3)^h by the binomial theorem,
so exponentially many states are needed. A uniform greedy
membership error bound implies the same rank error by placing
each test set first.

This is a lower bound on representing this particular cut. The
matroid itself takes linear comparisons by independent selections.
It also explains why this method alone cannot justify bounded
messages on arbitrary cuts.

## Verification

[Lean](../../LinearMatroid/ProjectedVariation.lean) proves the exact
potential characterisation, contraction (1) for arbitrary hidden
bits with attained minima, monotone substitution, the triangle
inequality and the collision inequality. The rank interpretations,
algorithm and summations are written proofs.
[The checker](../../scripts/check_projected_variation.py) uses subset DP to test
both directed inequalities over all orders in 500 random unions
and 500 two-edge layouts with unrelated groupings. It enumerates
states and does not benchmark the comparison algorithms.
