# How much paired width remains after comparisons?

[Routing through gap prices](../trees/TREE_SLOTS.md) characterises exactly
which comparisons a tree can cover. Testing its cuts independently
can lose a logarithmic factor even on a matching.

We can reuse [delayed packs](../structure/DELAY_PACKS.md) after learning comparisons.
There is an exact way to measure its structural parameter with **only
orders still possible**. This also gives a limitation on preparation
with a fixed layout, and a composition rule for matroid unions.

Work with a matroid M and a strict partial order P of known comparisons.
Use the [ideal extension](IDEAL_GAP.md#another-route-for-ordinary-sets)

    r_J(X) = min over ideals I of P [ r_M(I) + |X − I| ].

It agrees with M on every ideal and dominates M everywhere. Consequently
J gives the same greedy decisions on all compatible orders. It can have
additional bases. It is the largest possible rank agreeing on the ideals.

## Exact formula

Fix a cut A,B. For a compatible order take the true optimum G and
form the DAG consisting of P and all exchange arcs x → y at G in M
(winner x, loser y, G−x+y a basis). Close it transitively. Keep
winner-to-loser paths whose endpoints lie on opposite shores. View
each as the closed interval between its endpoints in this order.

**Theorem.** The paired width of J at the cut equals the largest
number of disjoint such intervals in **one compatible order**, maximised
over compatible orders. Both directions can be mixed.

In particular, let w be the maximum analogous packing of just the
original crossing exchanges at G. Let a count disjoint intervals of
crossing P comparisons, again maximised over compatible orders.
Then

    w ≤ paired width of J ≤ w + a.

Indeed each path between shores uses a crossing step, and disjoint
paths in time give disjoint steps. Also a ≤ 2b for the directional
[triangular width](IDEAL_BLOCKS.md) b, by reading the steps of each
direction from left to right. These estimates need no rank bound on
a single interval. A uniform matroid can have linear connectivity
in that interval but only one disjoint exchange.

On any supplied subcubic layout take the maximum right hand side K
over edges. The deterministic additional comparison cost is

    O(n log₂(2+K)).

Compute J structurally and use delayed packs on it, including for
the recursive minors. No compatibility restriction on the intermediate
pack orders is needed. Only the final answer is transferred back to M.
We may search layouts and discard any unwanted initial comparisons
for free. The actual costs of obtaining the initial information still
have to be paid.

### Which exchanges does J add?

For a basis G, a set is tight if its rank equals its number of G
members. In any matroid these sets are exactly the downsets of the
exchange arcs at G. Each outsider in the set must be spanned by the
inside winners, equivalently all its fundamental neighbours must be
present. In particular x → y is an exchange iff every tight set
containing y contains x, for winner x and loser y.

For a compatible optimum G the tight **ideals** in M are exactly
the downsets of the DAG above. They are tight in J too. Conversely
if X is tight in J and I attains its rank formula, then

    |G ∩ X| ≤ |G ∩ I| + |X − I| ≤ r_M(I) + |X − I| = |G ∩ X|.

Thus I is tight in M, contains every loser of X and has no winners
outside X. Any X separating y from x therefore gives a tight ideal
separating them. This proves that the crossing paths count exactly
the crossing exchanges in J on this order.

### Why compatible orders attain the unrestricted maximum

For any rank f and nested sets S ⊆ T, form U from the A part of T
and the B part of S, and V the other way round. Write

    D_f(S,T) = f(U) + f(V) − f(S) − f(T).

For matroid ranks this is the connectivity of the slice on T − S
after contracting S. The maximum number of positive steps in an
increasing chain is exactly [paired width](../structure/DELAY_PACKS.md#what-a-cut-measures).
Equivalently take disjoint crossing exchange intervals at the optimum:
a slice has positive connectivity iff its fundamental graph at its
greedy basis has a crossing edge. A basis split with no crossing
exchange spans each shore separately, proving the converse. Slice
exchanges are precisely the induced exchanges at the full optimum,
since the earlier winners span the contracted prefix and the later
winners are independent over the entire slice.

Choose a chain attaining paired width in J. At every S choose the
greatest minimising ideal I(S). These are nested. For S ⊆ T, test
the intersection at S and union at T. By submodularity and the
elementwise uncovered counts their combined cost cannot increase,
so the union is optimal at T. The same argument at equal inputs
gives a greatest minimiser.

**Each positive step S ⊆ T stays positive at I(S) ⊆ I(T).**
Indeed mix the two minimisers along the same cut to get U',V'.
They need not be ideals. Use the rank Lipschitz inequality in J,

    r_J(U) ≤ r_J(U') + |U − U'|,    r_J(V) ≤ r_J(V') + |V − V'|.

The extra counts sum to |S − I(S)| + |T − I(T)|. Subtracting the
two attained costs gives D_J(S,T) ≤ D_J(I(S),I(T)). Extend the
nested ideals to a compatible order. Each positive step now gives
a disjoint crossing exchange in that order, proving the formula.

## A limit on preparing a fixed layout

For any fixed layout, the worst input after **any amount of comparison
preparation** still has paired width at least the original maximum
paired width p on that layout, if we use this ideal extension. Take a
cut attaining p and an order witnessing p disjoint original exchanges.
This order remains compatible with every truthful transcript. The
lower bound w applies even if all prices have been sorted. The empty
transcript attains p, so this worst-case parameter cannot improve.

This is a limitation of the parameter. With a complete transcript
the answer itself is free. The argument allows arbitrary adaptive
comparisons on a predetermined layout. It does not choose one order
simultaneously spoiling all possible layouts, and says nothing about
a solver that retires labels first or uses another rank completion.

There is a related obstruction even for the earlier
[local defect](IDEAL_CUTS.md) estimate. Suppose b and k are the
directional width and local defect on the offending cut. In the
witness order split the whole list into consecutive runs, ending a
run just **before** it would include a crossing comparison internally.
There are at most 2b boundaries: the comparisons triggering the
boundaries have disjoint interiors, with later sources at or after
earlier targets, so each direction forms a triangular list.
At most one disjoint exchange interval straddles each boundary.
Inside a run both mixed prefixes are ideals because no comparisons
cross internally. Slice connectivity is thus at most k. The number
of disjoint crossing exchanges inside the run is at most that
connectivity, by the slice characterisation and minor monotonicity
of connectivity. Consequently

    p ≤ (2b+1)k + 2b.

In particular a strategy trying to force bounded b and k on a fixed
layout must fail when its original paired width is unbounded.

## Composition without any prior comparisons

The mixing argument also works when the rank on visible labels X is

    r(X) = min over hidden bits Z of F(X,Z)

for a finite jointly submodular table F. Extend each cut to the
hidden variables in any manner, independently per cut. Lift a visible
chain to the greatest minimising joint states, which are nested as
above. Mixing those states gives feasible candidates at the mixed
visible inputs. Hence the visible D is bounded by the joint D.

If F is a sum of submodular terms, each positive step must be positive
in at least one term. Thus the output paired width is at most the
**sum of the maximum counts of positive steps** for the terms, using
their induced cuts. Even a huge table may contribute only one.
The argument permits subtracting submodular terms as long as F stays
submodular, since the subtracted defects are nonnegative.

For instance for a matroid union take

    F(X,Z) = |X − Z| + Σᵢ rᵢ(Z).

Put each hidden copy on its visible label's shore. The uncovered
term contributes zero. On every cut

    p(union) ≤ Σᵢ p(operand i).

Thus a common layout with bounded total crossing paired width gives
deterministic linear comparisons, with unrestricted operand sizes
and overlaps. For example, one can combine a bounded number of
matroids of bounded paired width on a common layout, or allow any
number when few cross each cut. This is a structural alternative to
[sparse incidence](../adaptive-tests/UNION_ROUTES.md). The bound is on comparisons,
with arbitrary unweighted work.

## Formal scope

[IdealPairs.lean](../../LinearMatroid/IdealPairs.lean) uses the positive-step
definition of paired width. It constructs the ideal completion and
proves that every bound on ideal chains holds on all chains and
conversely. It also proves subadditivity for two operands given the
matroid union rank formula. The translation to exchange paths, the
layout consequences and the general hidden-table statement are
written arguments.
