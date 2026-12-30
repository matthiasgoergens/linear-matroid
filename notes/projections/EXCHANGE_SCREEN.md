# Correct a whole menu on the endpoints of failed predictions

[Sharing path shortcuts](PATH_SHORTCUTS.md) minimises the common set of enabled swaps in linear comparisons even when learning the separate costs would require sorting.

Suppose we have many proposed bases. Each may get a different part of
the price order right. Can we keep the best prefix counts from all of
them with a single recursive call? Here is an exact test for a proposed
way to do that. The quantity to minimise is the number of **labels**
touched by errors. Even quadratically many predictions can be checked
in expected linear comparisons.

Minimise, with ties broken publicly. Pick a reference basis D and any
bipartite graph H between outsiders x and incumbents y in D. An edge
predicts y cheaper than x. It need not represent a legal exchange.

1. Mark both ends of every failure x cheaper than y. To find the union S,
   compare each incumbent to its cheapest neighbour and each outsider
   to its dearest neighbour, skipping empty lists. Two calls to
   [batched set extrema](../../THEORY.md#verification-and-sampling)
   suffice. Never list the failed edges.
2. Freeze D outside S. Contract D−S, delete the other unmarked labels,
   optimise on S and lift by adjoining D−S. Call the result F.

D is feasible under the freezes, so greedy gives F(P) ≥ D(P) for
every cheap prefix P, writing B(P) = |B ∩ P|. How much can F lose
against another basis C?

## Exact worst loss

Fix C. Write L = C−D, R = D−C, q = |L| = |R|. Neighbourhoods N below
use **only** H between L and R. For a basis B define the
[rank gain](../exchanges/RANK_PROFILE.md)

    g_B(A,Z) = r((B−Z) ∪ A) − |B−Z|,

where A is outside B and Z is inside B. It increases weakly with
either argument, since dropping a label costs at most one rank.
For X ⊆ L and Y ⊆ R the same rank set gives

    g_D(X,Y) = |X| + |Y| − q + g_C(R−Y,L−X).                 (1)

**Theorem.** The maximum of C(P)−F(P) over all price orders and
prefixes is exactly

    max   |U| + |V| − g_C(N(U) ∪ V, N(V) ∪ U),               (2)

over U ⊆ L, V ⊆ R with no edge between U and V. The empty choice
gives zero. Take the maximum over C for any fixed menu. If existing
comparisons restrict the orders, (2) still suffices as an upper bound.

**Upper bound.** Put X = L ∩ P and Y = R−P. Then C(P)−D(P) =
|X|+|Y|−q. Greedy in the frozen minor gives exactly

    F(P)−D(P) = g_D(S ∩ (P−D), S ∩ (D−P)).

Indeed the contracted rows and all marked cheap rows together are D
minus the marked late rows. In the rectangle X by Y every edge fails.
Let U and V be the isolated vertices on its two sides. The gain is
at least g_D(X−U,Y−V). Subtract and apply (1). The remaining reverse
gain has arguments (R−Y) ∪ V and (L−X) ∪ U, containing those in (2)
because U has no neighbours in Y and V has none in X.

**Witness.** Given U,V as in (2), set X = L−N(V), Y = R−N(U).
These contain U,V respectively. Order the labels in four groups,

    D−Y   |   X   |   Y   |   remaining outsiders.

Cut after X. Only edges from X to Y fail, even if H has arbitrary
edges outside L by R. No label of U or V is marked. Thus the gain
is at most g_D(X−U,Y−V). This time the two reverse arguments are
exactly those of (2), proving the lower bound.

This lets us search for H using unweighted operations alone. Adding
edges preserves safety. In particular we can design graphs separately
for different proposals and take their union, then pay once for all
marked labels.

## How few edges suffice for zero loss?

For one pair at least q edges are necessary. A Hall violation gives
U and V = R−N(U) with |U|+|V| > q, whereas the gain in (2) is at
most q. With exactly q edges we must have a perfect matching.

Such a matching works **iff every subset of its swaps preserves a
basis** (strong base orderability for this pair). Set V empty in
(2) to see that C−U+N(U) must be a basis for each U. Conversely the
matched edges touching U and V are disjoint as sets of edges. Swapping
their union gives exactly the full gain required in (2).

There is always a graph that works. Take the fundamental exchanges
relative to D between L and R. In the minor contracting C ∩ D and
restricting to L ∪ R, each unmarked outsider is dearest in its
fundamental circuit, and each unmarked incumbent cheapest in its
fundamental cocircuit. So the optimum of that minor respects the
freezes. Lift it by adding the common labels. It dominates C and is
feasible for the correction, hence F dominates C too.

### Remove edges that occur in no perfect matching

This pruning is always safe for the fundamental graph of a pair.
A perfect matching exists by Hall since each subset of L is independent
and spanned by its neighbours in R in the minor above. Fix one matching,
identify matched pairs, and draw arcs from row index to outsider index
for each fundamental edge. Order the strongly connected components
topologically. Exactly the edges internal to components occur in some
perfect matching, by alternating cycles.

Every initial segment of components has its outsiders spanned by its
rows. They have equal size and are independent on each side, so the
spans agree. In each component contract all earlier rows and restrict
to the component. Both sides are bases there, and fundamental exchanges
are precisely the internal ones, by testing the replacement in the
original row basis (later rows extend the whole initial span).
Optimise each component separately as above. Concatenating these
answers gives a basis by induction on the equal spans. It respects all
freezes and dominates C by summing prefix counts. Thus the pruned
graph suffices. We may even substitute any safe graph in each component.

For example take binary unit rows d₁,…,d_q and xᵢ = d₁+⋯+dᵢ, with
distinct labels even for parallel vectors. The graph has q(q+1)/2
edges, but only the diagonal survives. In price order

    d_q, x_q, d_{q−1}, x_{q−1}, …, d₁, x₁

the full graph marks 2q−2 labels for q ≥ 1. The diagonal marks **none**.
The gain comes from changing the recursive problem size.

## What would suffice for linear comparisons?

On each minor of size n, spend expected O(n) comparisons preparing D,
a menu and a graph passing (2) with constant tolerance t for every
proposal. Let h count true nonempty prefix positions where some proposal
is within a constant k of the prefix rank. The witness may change at
every position. It suffices that for some fixed ε > 0 on every input

    E[h − |S|] ≥ εn.                                         (3)

Solve the marked minor recursively. F is within k+t at those h positions.
As in [merging forecasts](PRICE_MERGE.md), k+t+2 rounds of
[prefix repair](../repair/PREFIX_REPAIR.md) retire at least h labels.
Recurse on the survivors. Neither h nor its witnesses need be found.
The two children together have expected size at most (1−ε)n. Using
fresh randomness on each child, expected total size per generation
decays geometrically, even if a child occasionally has size n.
This proves almost sure termination and expected linear comparisons.

Finding such preparations in general remains open. The condition is
also necessary in the unrestricted preparation model, trivially by
taking the optimum itself as D and sole proposal with no edges.
The substantive target is to construct the preparation more cheaply
than solving the whole problem. Compare the sequential
[walk](MERGE_WALK.md) and [one augmentation](AUGMENT_MERGE.md).

## Checks

[Lean](../../LinearMatroid/ExchangeScreen.lean) proves the equivalence
between the rectangle bound using isolated vertices and test (2) at
any tolerance, assuming monotone gains and (1). The matroid and order
interpretations, pruning and recursion above are paper proofs.

[Exhaustive check](../../scripts/check_exchange_screen.py) compares
(2) with greedy under the freezes for all ordered basis pairs, graphs
on their differences and price orders for the 68 labelled four-element
matroids and the cycle matroid of K₄. All 12 ordered complementary
tree pairs require five edges each for zero loss.
