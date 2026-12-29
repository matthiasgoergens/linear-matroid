# Changing reference bases without losing the intermediate answers

A [fixed reference](CUT_LOAD.md) gives one projected optimum per node.
[Independent forecasts](FLEXIBLE_BLOCK.md) can help certify the root.
Here we allow a **menu of outside decisions at each node** and recover
all its projections. We also give a limitation of using the resulting
uncertainty as a comparison budget, already on ordinary selection.

## What can change inside one block?

Minimise in a strict order on E. Leave all m labels of U free. Outside U
allow contraction from C, deletion from D and release everywhere. C and D
are outside sets, possibly overlapping. Assume some basis B has B−U ⊆ C
and (E−B)−U ⊆ D. We need no independence of C. Put

    W = C−D,    Z = D−C,    T = C ∩ D,
    δ = r(C) + r*(D) − |E−U|.

Thus δ ≥ 0 by the two parts of the reference. It is the connectivity of
U in (M/W) \\ Z. Indeed W is independent, Z coindependent and expanding
the two shore ranks minus the total rank gives

    r(W ∪ U) + r(C) − r(W) − r(E) = δ.

Let L be the internal greedy winners after contracting C and releasing
everything else. In the reversed dual contract D and release everything
else. Let H be U minus the internal dual winners. Then **exactly H−L
can change membership**. In any allowed context the predecessors of an
internal element, counting contractions first, form a subset of those
in the first solve. Hence L always wins. Apply this also in the dual
to see that U−H always loses. Both extremes are themselves allowed.

Let u,v count the external winners in the respective solves. The two
free ranks sum to m−δ, so

    g = |H−L| = δ + u + v.

This also gives the exact price range of g. Put W first, U next and Z
last, placing T anywhere. Then u=v=0 since U spans after contraction
in both solves by the reference assumption. Interchange W and Z and
both external groups win up to their full ranks in the contractions.
Thus the maximum is λ(U) = r(E−U)+r*(E−U)−|E−U|. For the gap d of any
single compatible reference we have

    d ≤ g ≤ d + δ.

The first inequality follows by menu inclusion. For the second, the
smaller contractions of the single reference retain every external
winner of the corresponding larger contraction, by the same predecessor
argument. Its structural term is zero.

As in [block walks](../layouts/BLOCK_WALK.md), an anchor can now be any
internal answer A in this interval. Predict A and U−A for the two full
solves, predicting no external winners. Total symmetric difference is

    |A−L| + |H−A| + u + v = 2g−δ.

Thus for disjoint atoms with separate menus and anchors we retain the
expected O(n + G log₂(2+G)) preparation for G the sum of their gaps.
Use [batch correction](../batches/LOCAL_CORE_BILL.md) and sort the union
of the gaps. Any query releasing a union of atoms and freezing the rest
in a way allowed at each released atom needs no further comparisons.
Contract all their certain winners along with the prescribed contractions,
delete certain losers and scan the remaining sorted labels. Simultaneous
fixing works since the true optimum satisfies every fixing.

## A tree needs no supplied answers

Take a binary hierarchy with singleton leaves. Permissions only grow
on descending an edge. For example give every node one or more arbitrary
reference bases. At U take the unions of the outside decisions specified
at U and its ancestors, each decision applying only outside the node
that specified it. This permits mixtures even within one query.

At each node prepare two lists. Contract C, choose an unweighted basis
I inside U for this contraction and optimise on I ∪ Z. Keep the winning
members of Z. Repeat in the reversed dual with D and W. Write s for the
sum of list lengths. The tests have exactly s missed winners between
them when forecasting the internal bases. All true external winners
are listed since the tests omit only internal competitors. Thus

    g ≤ δ+s ≤ λ(U),

where the last bound uses s ≤ r(E−U)−r(C) + r*(E−U)−r*(D).
With b and L₀ the double logarithm and optimisation factor of
[local core accounting](../batches/LOCAL_CORE_BILL.md), all nodes together
cost in expectation on every order

    O(n + Σ_U [δ(U) + s(U) b(s(U)) L₀(s(U))]).

Here b(x)=1+log₂ log₂(2+x), H₀(x)=1+log* max(2,x) and
L₀(x)=H₀(x) log₂²(2H₀(x)). Charge any comparisons used to choose
the tree and permissions separately.

To prove it, batch all tests in each polarity. Then work bottom up,
storing L, H and the sorted gap. Merge the two child gaps (start
with the singleton at a leaf). Both parent endpoints are allowed
contexts at both children. Hence we can fix all settled internal labels
in both solves, swapping wins and losses for the dual. We can also
delete every omitted external competitor, since it loses in the full
endpoint. These fixings are simultaneous. Only the merged sorted chain
and at most s external labels remain. Use the
[free chain theorem](../batches/FREE_CHAIN.md) with unit drops for the
two solves, at expected cost O(s L₀(s)), zero for s=0. Filter the merged
chain to the parent gap. Each stored gap is merged at most once, which
proves the bound. At the root both endpoints give the global optimum.

At any node, contract any K ⊆ C with (E−U)−K ⊆ D and delete the rest
outside. The projected answer needs no further comparisons, even for
adaptive choices. Fix L and U−H and scan the stored gap. Taking both
permissions full everywhere makes s zero and recovers the connectivity
budget. A single common reference recovers the cut load algorithm.

## Why a fixed hierarchy cannot settle the general problem this way

Even allowing a different reference at every node, for **every** binary
tree and menus chosen independently of the prices, the expected sum of
gaps on a uniform random order of the uniform matroid of rank r on n=2r
labels is Ω(n log n). This includes randomised price-independent designs.

Fix a node and just one compatible reference. Write b for its internal
basis count and a=m−b. Its lower solve chooses b winners among m internal
and r−a external labels. By symmetry, and then the dual calculation,

    E g ≥ E d = b(r−a)/(r+b) + a(r−b)/(r+a)
              ≥ m(n−m)/(2n).

Indeed replace the denominators by 2r. Twice the resulting numerator
minus m(n−m) is (a−b)². Summing m(n−m) over child edges counts the
sum of tree distances over unordered pairs of leaves. From each leaf
only O(2^k) leaves are within k edges since the maximum degree is three.
Take k=floor((log₂ n)/2). This proves the claim even on unbalanced trees.

This rules out a universal linear **sum of gaps** for such designs.
It gives no comparison lower bound for algorithms that reuse work,
choose references after comparisons or bypass the gaps by selection.

[Lean](../../LinearMatroid/ReferenceChanges.lean) checks persistence,
the counting identities and inequalities under their numerical
hypotheses, including the quadratic inequality for selection. The tree
algorithm and expectation argument are written proofs.
[Small checks](../../scripts/check_reference_changes.py) use direct greedy
in place of the comparison subroutines and enumerate all allowed frozen
mixtures at each tested node.
