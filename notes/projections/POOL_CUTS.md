# Intersecting winner lists across cuts

[Stable partners](STABLE_PARTNERS.md) learns one pairing for all interleavings when mean complementary overlap is small.

[Capped count correction](../batches/COUNT_CAPS.md) charges the overlap itself for whole partitions, even with arbitrarily many blocks.

An old label can serve several parts of a decomposition. Keep **all**
the parts that still have a claim on it. Counting the extra copies
bounds both the space for the local problems and the error after
solving them. We can measure this before doing any local work.

Use the [two-basis problem](PARTIAL_STEP.md). The ground set consists
of two disjoint bases B (old) and C (incoming) of size q. Minimise
with a strict tie break. For A ⊆ C, contract C − A. Write

* W(A) for the minimum basis using only B after this contraction,
* F(A) for the minimum basis using B and A after the same contraction.

Each has size |A|. With G the global optimum,

    F(A) ⊆ G,   F(A) ∩ B ⊆ W(A),   W(A) ⊆ W(S) whenever A ⊆ S.

Indeed, deleting rivals and shrinking the set of forced labels
preserve the greedy test of increasing rank over one's predecessors.
The first and last inclusions shrink the forced set, treating the
previously forced labels as ordinary candidates.

## What a batch buys

Give a public menu of bipartitions of C. For each side S pick a
basis of the old projection by free unweighted search and a miss
cap t_S. Use [capped correction](../batches/CAPPED_BATCH.md) to
recover W(S) or learn that the forecast misses more than its cap.
The expected comparison cost is

    O(q log₂(2 + Q/q)),    Q = Σ_S (1+t_S)².

Keep every successful side, including one-sided successes. In the
special case of testing for disjoint W lists on the two sides, use
the [feasible assignment](PREFIX_BLOCKS.md) as the two forecasts
and zero caps. Disjointness forces *every* feasible assignment to be
correct. Thus we test any O(q) proposed cuts exactly in expected O(q)
comparisons on arbitrary matroids.

For instance, take every edge cut of a public tree on C. Remove
each edge whose cut passes. This gives the finest partition into
connected subtrees which splits the residual matroid on C after
every old prefix. Indeed the passing cuts are precisely unions of
the [finest prefix blocks](PREFIX_BLOCKS.md), so their common
refinement still splits. Every edge between distinct parts of any
connected valid partition has to pass. If the true finest blocks
are connected this recovers them, without a representation or
a size bound. The [matrix algorithm](../batches/ACTIVE_SPAN.md)
can dispense with the tree for representable matroids.

## A certificate for any proposed partition

After the batch choose **any** partition of C into blocks A. Form

    U_A = intersection of W(S) over successful S containing A,
    m(x) = number of U_A containing old label x,
    D = Σ_{x in B} max(0,m(x)−1).

An empty intersection means B. The partition may depend on all
the reports. Computing D needs no further comparisons. Each U_A
contains W(A), so solving on A ∪ U_A after contracting C − A
returns exactly F(A). We have retained all the winners, and deleting
losers preserves greedy. Total local input size is at most 2q+D.

The union of these exact results gives **at least q−D certified
global winners**. Each incoming winner can occur only once and
each old label at most m(x) times. The lists have total length q.
For the error bound we must count duplicates even if other labels
are missing. Subtracting q from total pool size would give zero
on singleton blocks of a uniform matroid where every pool is the
same one-element list.

An elementary alternative uses one selection per block. Take the
|A| cheapest keys T_A of A ∪ U_A and measure

    δ_A = q − r((C − A) ∪ T_A).

Exactly δ_A members of T_A miss F(A), by greedy prefix rank.
The union mask misses at most D + Σ δ_A global winners and adds
at most Σ δ_A losers. With

    J = 1 + log* q,   L = ⌈J log₂(2J)⌉,   P = ⌈L(1+log₂ L)⌉,

[repair](../repair/SAMPLE_POTENTIAL.md) using the
[general solver](../general/FUTURE_TREES.md) gives the exact optimum
in expected

    O(q log₂(2 + Q/q) + P(D + Σ δ_A))

comparisons for fixed input and deterministic menu, forecasts and
partition rule. Assume q positive. In particular Q = O(q) and
D + Σ δ_A = O(q/P) suffice for linear comparisons regardless of
block size. The δ terms become known only after selection. They
vanish when the retained local problems are uniform.

## A sharper rule for tree cuts

For a cut S,T with both answers available let e = |W(S) ∩ W(T)|.
Split one current block into two nonempty parts along the cut.
The children's pools are subsets of their parent's pool. A label
creates an extra copy only if it belongs to both side lists.
Consequently

    D ≤ sum of e over splitting operations.

A public tree can be cut at any subset of successful edges after
seeing their overlaps, paying each chosen edge once. The same
argument applies to any binary refinement, charging a reused cut
each time. The direct D can be smaller, since other tests may
eliminate copies. [Lean](../../LinearMatroid/PoolCuts.lean) checks
the pool inclusion given the two persistence hypotheses and the
per-key and summed binary refinement inequalities. The algorithm
and matroid arguments are written proofs.

This gives a search criterion with no need to predict local prices.
For example, suppose each admissible block has a local exact solver
costing at most c times its retained input size, for a fixed c.
Admissibility must be testable structurally. Find a tree pruning
into admissible blocks minimising the sum of edge overlaps by free
search, when one exists. With Q = O(q) and overlap sum O(q/P)
this suffices for exact expected linear comparisons including repair.
With sum at most q/2 the local solves alone certify half the rank.
No promise that such a pruning exists in general is known.

## Cheap to use can be expensive to forecast

Even a single cut of overlap one can escape both small caps.
Over the binary field take C the coordinate basis and

    b_i = c_i + c_{i+1}  for i < q,    b_q = c_q.

Cut the coordinates by parity. Every old column touches at most one
coordinate on each side. The unique feasible assignment sends b_i
to the side of c_i. Indeed c₁ forces b₁, then c₂ forces b₂ and so
on. With b₁ cheapest through b_q dearest, the winner for c₁ is b₁
and the winner for every c_i with i > 1 is b_{i−1}. The side lists
share only b₁ and omit only b_q. Yet the two feasible forecasts miss
q−1 winners in total. This is a limitation of those forecasts, not
a lower bound on discovering the cut. Even on this example the
parity projections are just sets of parallel classes.

The remaining question is how to buy **low overlap** reports cheaply
when feasible assignments are far away. One cannot infer their
forecast cost from overlap alone.
