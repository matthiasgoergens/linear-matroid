# Sweeping supports through a tree

Suppose comparisons have already certified that every label in D(x)
is cheaper than x. Work in a matroid M, possibly after contraction,
with strict priorities. Set aside a set H of exceptional labels.
For every other label x supply a set T(x) of rows from R with

    x ∈ cl(D(x) ∪ T(x)).

Rows may name themselves. Search for supports is free. Predecessors
can include exceptions, other outsiders, or labels we later discard.
No order among them is required. This is the input of the
[two-forest filter](../graphic/PREDECESSOR_FOREST.md) with the
two-endpoint condition replaced by a width condition.

**List theorem.** Join every pair of rows occurring together in
some T(x). For bounded treewidth of this graph, deterministic linear
additional comparisons give a list K of at most |R| nonexceptional
labels containing every nonexceptional winner. If R is a basis,
restricting to K ∪ H therefore preserves the optimum and leaves at
most |H| labels in excess of rank. For H empty this solves the problem.

## The sweep

Root a tree decomposition. Every support fits in a bag by the subtree
intersection property for cliques. Assign each nonexceptional label
to one such bag, allowing an empty bag for an empty graph. Use O(n)
bags with at most two children and at most one assigned label apiece.
Indeed contract adjacent nested bags until every nonroot bag introduces
a row, then use copies to accommodate children and assigned labels.

At a bag T let S be its intersection with its parent, empty at the
root. Merge the sorted lists from the children and the local label.
Every incoming x is spanned by T together with its current certified
predecessors D(x). Start P empty. In cheap-first order do the following.

1. Add D(x) to P.
2. If x is spanned by P, discard it.
3. Otherwise if x raises rank even over P ∪ S, put it permanently in K.
4. In the remaining case send x to the parent with support S and
   predecessor set a copy of P.
5. In all cases add x to P before continuing.

Every member of P at the test is cheaper than x by transitivity.
Thus discards are genuine losers and the outgoing certificates are
valid. Keep using the full matroid for these tests. For example, if
h = e₁ + e₂ precedes x = e₂, then x has support {e₁} given h.
Deleting the exceptional h first would invalidate this explanation.

Write r(U | V) = r(U ∪ V) − r(V). It never increases as V grows.
When we add a label not spanned by V but spanned by V ∪ U, it drops
by one. Apply this observation twice.

* Each permanent addition spends a unit of r(T | P ∪ S). There
  are at most r(T | S) ≤ |T − S| such additions here.
* Each outgoing label spends a unit of r(S | P). There are at most
  r(S) ≤ |S|, hence none at the root.

Each row has a unique highest bag, so the first bounds sum to at
most |R|. The second bounds give O(n(w+1)) comparisons for width w
by merging. No comparisons are spent managing the predecessor sets.
These are comparison bounds only.

The local argument even allows arbitrary outgoing S chosen after
the merge. Any tree of merges with incoming supports contained in
the respective T works, provided the root sends nothing. Charge
Σ r(T | S) for list size and the sum of incoming list lengths for
binary merges. This gives a way to try adaptive choices of separators.

## A different bound when there are no exceptions

Let R be a basis and H empty. Use the bipartite incidence graph
on rows and outsiders with edges x to T(x), taking row supports
to be singletons naming themselves. **Treewidth w here suffices for
O(n log₂(2+w)) deterministic additional comparisons**, even for
unbounded support sizes.

In every extension of the transcript, the winners match bijectively
to rows along the supplied supports. Indeed fix any subset X of
winners and let U be the union of its supports. During the entire
greedy scan let P be the full prefix already seen. At every x in X,
r(U | P) drops by one since D(x) is already present. Thus
|X| ≤ r(U) ≤ |U|, proving Hall's condition.

For a cut A the winner count inside minus the row count inside equals
the number of inside winners matched out minus outside winners matched
in. The range across extensions is at most the maximum crossing
matching size. Take the outgoing edges of a maximising extension and
the incoming edges of a minimising one. These have disjoint endpoints
because the two directions use opposite sides of the bipartition
inside A and also outside A.

Attach a leaf for each vertex to a bag containing it, binarise by
bag duplication and suppress redundant nodes. Each resulting cut
has a crossing vertex cover of size at most w+1, since an endpoint
of every crossing edge must occur at the separating bag. Apply the
[chain range theorem](../boundaries/CHAIN_RANGE.md). The proof even
allows a different reference and supports for each cut, provided
all certificates follow from the same transcript.

## Five paths with arbitrary predecessors

All the single-reference and path bounds of [Five paths](../rivals/FIVE_PATHS.md)
hold with improving arcs drawn **only to rows in the supplied supports**
that the outsider beats. The supports must be known before looking
for the cut. They can differ between references.

Use the same capped-cost cut S and six batches of maxima. Set aside
outsiders with six or more hits, then remove vertices to treewidth
three in the remaining incidence graph as there. Let A be the removed
rows and H all set-aside or removed outsiders. Contract all rows
outside R = S − A. For every remaining outsider, the nonhit rows
of its support in R are certified cheaper and can join D(x).
Contracted labels can be dropped from both sets. The resulting
supports have size at most five.

Replace each outsider in every bag by its remaining neighbours.
This gives bags of size at most twenty for the row graph. For each
row the added subtrees all meet its own subtree at an edge bag.
Use the list theorem, keeping H available as predecessors. Restrict
to K ∪ H. The rank is |R|, the size at most |R| + |H|, and winners
lift through contraction by diminishing returns. These are exactly
the inequalities needed in the cut calculation. In particular for
complementary references we still get

    E[2 rank − size] ≥ p(100,19)/200 − εn.

## A dense pair of bases where this changes the path test

Over the rationals take r > 121, L the lower shift, A = I + L + ⋯ + L⁵,
u = A1, vᵀ = 1ᵀA with 1 the all-ones vector. Use columns [I | Q]
where Q = A + uvᵀ. Both fundamental graphs are complete. Q is
positive and Q⁻¹ = A⁻¹ − 11ᵀ/(1 + 1ᵀA1) has no zero entries since
A⁻¹ is integral.

Order the labels b₁,x₁,b₂,x₂,… with b from I and x from Q. The
original p(100,19) is O(1). Use six covers with arcs xᵢ to bᵢ₊ₛ
and bᵢ to xᵢ₊ₛ₋₁ for s = 1,…,6, omitting out-of-range arcs.
Each cover has boundedly many paths and we can repeat each at most
19 times to obtain 100 covers.

Find the cheapest column x₁. For j > 1 subtract (vⱼ/v₁)x₁ from xⱼ.
This gives support in the union of the row intervals of Aⱼ and A₁,
using D(xⱼ) = {x₁}. Keep full support for x₁ and leave the reverse
reference unchanged. For heads b₇,…,bᵣ each j > 1 now has at most
five hits. The path cut gives

    p(100,19) ≥ 100(r−6) − 100 − 95(r−1) = 5r−605.

Five offsets still work for p(29,7), so that test stays bounded.
This separates these particular tests. In fact the list theorem
solves this family for **every order** in linear comparisons. Set
aside the cheapest column xₚ, use it as predecessor throughout and
add its interval to every sliding window of six rows. This gives
bounded width. The final list including xₚ has size at most r+1,
so at most one circuit maximum remains to be found.

## Verification scope

[SupportSweep.lean](../../LinearMatroid/SupportSweep.lean) proves
predecessor propagation, the rank ledger, both local budgets and
classification. Its lists store the cheapest end last.
[The oracle check](../../scripts/check_support_sweep.py) tests the
tree recursion and the subset rank inequality against direct greedy.
The tree assembly, matching, path reduction and example above are
mathematical arguments outside Lean.

[Hidden sweeps](HIDDEN_SWEEP.md) discover bounded-width explanations through an unknown quotient, including pools of earlier columns.
