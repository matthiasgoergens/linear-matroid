# Pairing after comparisons with arbitrary laminar masks

[Permanent splits](IDEAL_SPLIT.md) give perfect opposite-shore pairings using only unknown comparisons with O(log³(2d)) loss on all ideals of any matroid.

[Freezing the cover](CORE_RIVALS.md) improves the cost of partial pairing after comparisons to O(√log(2d) · m/(d−m+1)), with √k in place of √log(2d) for k chains of ideals.

Let U,V extend the known comparisons P. Their greedy bases B,C
disagree on X = B − C and Y = C − B of size d each. For any
1 ≤ m ≤ d put q = d−m+1. There is one distribution on matchings
of m pairs between X and Y, **all reversing between U and V**,
such that for every mask A in k laminar families

    E #splits(A) ≤ (2km/q) s(A),
    s(A) = 2 rank(A) − |B ∩ A| − |C ∩ A|.

For k chains replace 2k by k. In particular we can take half the
pairs at constant loss for fixed k. We require neither ideals of P
nor equal signatures for comparable labels. The pairs need not be
feasible exchanges. We cannot infer progress merely from a reversal
of two particular witness orders.

Compare [general ideals](IDEAL_RIVALS.md), [signature joins](SIGNATURE_JOIN.md)
and [direct exchanges](FOREST_RIVALS.md). At full coverage the q
dependence here is expensive. [Cone prices](CONE_PRICES.md) avoid it
for chains when the pairs need not reverse.

## The general parameter

Arrange the masks as nodes of any rooted forest. Suppose that for
each reversing X,Y pair the masks separating the endpoints are the
union of at most h vertical path segments, each consisting entirely
of separating masks. The result holds with h in place of 2k.

In a laminar inclusion forest the masks containing one endpoint form
a root path. Removing the common part gives at most two segments.
For a chain at most one remains. More generally the forest may be
chosen purely for the incidence patterns of the rival pairs.

## One round of refinement

First contract B ∩ C and delete common losers, as in
[chain rivals](CHAIN_RIVALS.md). Contracting can only decrease the
slacks and tracing masks leaves each pair’s separating nodes unchanged.
Reuse B,C for the residual bases X,Y.

Assign nonnegative integer prices λ_A. Write S = Σ λ_A s(A).
Lay out each price along its root path, so a node of cumulative
price b with parent price a owns (a,b]. Use zero above each root.
Take spacing w = floor(S/q)+1. Choose a single integer shift
z in [0,w) for the entire forest. Select A when

    floor((b+z)/w) > floor((a+z)/w).

Over the w shifts the sum of these floor differences is b−a,
so the total bill of selected slacks over all shifts is at most S.
Since S < wq some shift has bill at most q−1. This also works for
S = 0, when every positive price is selected.

For this shift apply [additive refinement](../cuts/ZERO_FIRST.md)
to the selected masks. It replaces both scans by scans on the same
direct sum of cell minors. Their new bases B',C' satisfy

    |B − B'| + |C − C'| ≤ q−1.

Apply [inversion matching](../exchanges/INVERSION_MATCH.md) within
each cell between the new differences. Both orders inside a cell
are unchanged, so every pair reverses in the original orders, even
if the cell order itself violates P.

Keep pairs from X to Y. To see how many survive, start with X.
At most |B − B'| labels disappeared from B'. Every remaining label
either also entered C' or has a partner in C' − B'. In the former
case charge itself to C' − C. In the latter, a partner outside Y
lies in C' − C because C = Y. The two charges are disjoint
and injective, losing at most |C − C'| more. At least d−q+1 = m pairs remain.

Take any m of them. A separating segment for a retained pair
contains no selected node because both endpoints lie in one cell.
The cumulative prices at its boundaries have equal shifted quotients,
so its total price is at most w−1. Consequently

    total split price ≤ mh(w−1) ≤ mh S/q.

Scale rational prices, then use continuity and finite minimax to get
one distribution for all the masks. The matching can be found from
unweighted data and witness orders alone in the comparison model.

[PartialForest.lean](../../LinearMatroid/PartialForest.lean) checks
the cheap shift implication, endpoint accounting, segment bound and
integer spacing calculation. The assembly and minimax are written.
