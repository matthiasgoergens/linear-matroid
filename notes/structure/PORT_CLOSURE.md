# Which exchanges does a tree of bits add?

[Choosing a layout can cost sorting](PORT_SORTING.md) for small actual
error, even for a binary matroid with a public optimum on the input law.

Give a matroid M a tree layout, with labels at vertices. Draw one arrow
b → y at a basis B whenever b belongs to B, y does not, and replacing
b by y gives another basis. Route each arrow along the unique tree path
from its source to its target. More precisely, make one **port** for
each tree edge. Replace the arrow by the directed sequence

    b → first port → ... → last port → y.

Keep a direct arrow for endpoints at the same vertex. All routes using
an edge share its port, even if they traverse the edge in opposite
directions. At a port we can change routes. Merely meeting at a tree
vertex gives no such permission.

**Exchange theorem.** The [one-bit tree relaxation](SPLIT_WIDTH.md#many-edges-using-the-original-rank-everywhere)
N contains every basis of M. At each such basis B its exchange arrows
are **exactly the reachable winner-to-outsider pairs** in this graph.

Thus we can analyse the algorithm at just the true optimum G, even
though the algorithm never sees those routes. Minimise with strict
prices w (use positions after breaking ties by ID). On a supplied
subcubic leaf layout the following are equivalent.

* The linear-comparison tree solver for N returns G.
* No winner at G can reach a cheaper loser.
* We can assign a hidden price to each port so that prices are
  nondecreasing along every original exchange route at G, including
  the two labelled endpoints.

This is a deterministic linear comparison bound under the promise.
For an always correct algorithm, let t be the maximum matching size
of the reachable pairs in the wrong price order at G. With no promise
and no knowledge of t the expected cost is

    O(n + Pt),    P = O(H log₂³(2H)),    H = 1 + log* n.

In particular t = O(n/P) still gives linear comparisons. This trades
the local [one-price test](../ideals/PRICE_BLOCKS.md) for a compatibility test
across the entire tree. No bound on other orders, bases or minors is
needed. Unweighted work can be exponential.

## The rank calculation

For vertex v give each incident edge e the set S(v,e) of labels on the
far side. Write U(v) for the labels at v. For a query X and a subset Z
of selected ports form

    Q(v) = (X ∩ U(v)) ∪ ⋃_{e incident to v in Z} S(v,e).
    r_N(X) = min_Z [Σ_v r_M(Q(v)) − |Z| r_M(E)].

This is a submodular minimisation with unit label increments. For each
basis B of M and each setting, the excess above |B ∩ X| is exactly

    Σ_v (r_M(Q(v)) − |B ∩ Q(v)|).                            (1)

Indeed every selected edge contributes one extra count for every
member of B, split between its two ends. Each summand is nonnegative.
Maximising over B gives r_N ≥ r_M. At the empty and full sets choose
respectively no ports and all ports to see equality. Thus N is a
matroid of the same rank and B stays a basis. The [port tree solver](PORT_TREE.md)
uses deterministic O(n) comparisons on subcubic leaf layouts.

Call a set tight at B if its rank equals its count of B. For any
matroid, tightness means that every exchange arrow ending in the set
also starts there. Indeed each outsider in the set must be spanned
by the basis elements in the set, precisely containment of its
fundamental support. Conversely an arrow b → y exists iff **every**
tight set containing y contains b. For a missing arrow the fundamental
circuit of y itself is tight and omits b, including when y is a loop.

By (1), X is tight in N iff there is a Z making every Q(v) tight in M.
At a fixed vertex the labels are partitioned into private singletons
and incident branches. An arrow within one branch imposes no condition.
An arrow between parts says that selecting the destination part forces
selection of the source part. These are exactly the consecutive steps
of the route at this vertex. Hence X must lift to a predecessor-closed
set of labels and ports. Equivalently X is closed under reachability
among labels. Necessity follows along paths. For sufficiency take all
predecessors of X, including X itself. This proves the exchange theorem
by the tight-set test for arrows.

## From routes to prices and errors

A basis is greedy exactly when all its exchange arrows point towards
dearer labels. Monotone port prices imply this for N by transitivity.
Conversely assign each port the largest price of a winner reaching it
(or zero if none). The predecessor sets can only grow along port arcs,
and the last step to a loser is safe by the no-inversion assumption.
If literal gap numbers are desired, the final inequality is strict
for any port reaching a loser since all labels have distinct prices.

For the error bound let F be greedy in N. Take a minimum vertex cover of the inverted arrows at G in N.
By bipartite matching it has size t. Fix its members as in G, contracting
winners and deleting losers. In this minor the induced arrows at the
surviving G all point forward. Hence greedy there gives precisely the
surviving G. Each fixing can change at most one other greedy bit:
moving a label first or last preserves the other labels' relative
order, and the deletion answer contains the contraction answer with
size difference at most one by diminishing returns. Thus |G △ F| ≤ 2t.
Use F as a prediction for M and [repair](../general/KEY_SEAL.md) with fresh coins.
Only the proof uses the cover.

## Individual gaps need not fit together

Even three independent parallel pairs suffice. Place labels along a
path of four vertices as follows. Their names are their prices.

    {1,4} ----- {5} ----- {2} ----- {3,6}
            a         b         c

The pairs are (1,6), (4,5), (2,3). The optimum is {1,2,4}. Every cut
admits a single hitting gap for all crossing exchanges. But a must
have price at least 4 and c at most 2 in gap notation, while the
route of 1 → 6 requires a ≤ b ≤ c. Equivalently 4 can reach 3.
The tree relaxation takes {1,2,3}. Attaching all labels as individual
leaves gives the same obstruction on a subcubic leaf layout. This
also explains the [earlier simultaneous-split failure](SPLIT_WIDTH.md#why-measuring-just-the-actual-prefixes-fails).

In the other direction, take arbitrarily many parallel pairs crossing
one central cut, all cheap endpoints on one side and all dear ones on
the other. If every cheap endpoint precedes every dear one, one constant
price works on the entire tree. The cut has unbounded paired width
and can have arbitrarily large connectivity on both sides of a prefix
in a different order.

## Checks

[Lean](../../LinearMatroid/PortClosure.lean) proves projection by predecessor
closure, the reachability test from the tight-set lifting identity and
the simultaneous price extension theorem. The matroid interpretation,
cost and error analysis are written proofs. The [checker](../../scripts/check_port_closure.py)
compares all exchanges at 4,126 bases against independent rank-table
minimisation, including the displayed counterexample.
