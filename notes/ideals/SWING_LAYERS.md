# Charging prefix deficits to simultaneous switches

[One tall chain](SWING_BRIDGE.md) permits arbitrary cross comparisons
when the other labels have bounded height.

[Long sorted chains](SWING_CUT.md) of arbitrary lengths and number
admit exact expected linear comparisons at bounded switch size,
including a version with exceptional comparisons.

Let P be the partial order of known weight comparisons on a matroid
with n labels. Its height h counts labels on a longest chain. Write s
for the largest [switchable antichain](../lower-bounds/SWING.md). Then **one prepared
instance** admits exact optimisation in

    O(n (1 + hs))

expected additional comparisons, with no condition on the minors, the
number of known comparisons or other inputs. In particular bounded
height and bounded switches suffice. We can have arbitrarily many
labels in a layer. The bound can use the best subtranscript, found
by uncharged enumeration.

## An identity at every possible price prefix

Partition a linear extension into consecutive antichain layers. Taking
layers by longest chain ending at a label uses h layers. Let B be
greedy in this public order. More generally take any basis tight on
the cumulative ideals, meaning that each contains as many B labels
as its rank. This need not be the optimum for the true prices.

Fix any ideal S, for example any prefix of the hidden order. Start
with S and insert the elements of B outside S, layer by layer.
There are exactly

    d(S) = r(S) − |B ∩ S|

failed insertions, since the rank finishes at |B|. **The failed
labels of each layer are switchable together.**

Indeed write I for the cumulative ideal before a layer and J for
the one just after it. Let T be the B labels of that layer outside S.
The earlier B labels span I by tightness, so we are inserting T
over S ∪ I. All of T is independent over I. Every predecessor of a
failed label is in I. The set S ∪ I together with the successful
insertions spans every failed label, and contains neither a failure
nor a successor of a failure. This proves the two rank tests for a
switch. The argument gives a separate witness for each layer.

Equivalently, the exact contribution is the ideal defect of **I ∪ T**
and **I ∪ S**. Both are ideals because the layer is an antichain.
Their intersection is I, and their union spans J ∪ S since it
contains all J's basis labels. Charging the defect of J and I ∪ S
instead can undercount even on a single parallel pair when S contains
only the nonbasis label.

Write s(T) for the maximum size of a switchable subset of T in the
full transcript. Consequently

    d(S) ≤ ∑ over layers L of s((B ∩ L) minus S) ≤ hs.

The [prefix repair algorithm](../repair/PREFIX_REPAIR.md) now gives the stated
cost using the sum of deficits over the true prefixes. This argument
never has to discover the witnesses or the price prefixes.

## Only the active layers need to be counted

A basis label x outside S is active if B − x + y is a basis for some
y in S outside B. All failed insertions are active. Otherwise B minus
x spans S by the fundamental circuit test, so x increases rank even
over S together with all other B labels. In each summand we can thus
restrict T to active labels.

Even the layering can depend on S if B stays fixed. Add all arcs
from basis labels to their exchangeable outsiders to P and close
transitively, calling the result Q. Take B from any compatible order
so Q is acyclic. Every Q ideal is a tight P ideal, since each outsider
in it has its fundamental circuit inside it. For any antichain
partition of Q into consecutive layers we can apply the proof above.

In particular let a(S) be the height of Q restricted to active labels,
using reachability through **all** labels. Then

    d(S) ≤ s a(S).

To see this, give each active label the length of a longest chain of
active labels ending there. Schedule all active labels of each length
in one layer, first scheduling their as yet unscheduled strict
predecessors in topological order. These extra labels are inactive.
Finish the remaining inactive labels in any legal order. Only a(S)
layers can contribute. The restriction must be taken after closure.

The same active-layer test applies to the original fixed layering
without the arcs. For example if P consists of an ordered sequence
of unordered blocks, a prefix can have active labels only in the block
it cuts. Indeed activity in a later block would contradict the choice
of B by the reference order. Thus the bound is O(n(1+s)) for such
transcripts even with arbitrarily many blocks.

## Why the height factor appears

Take two chains x₁,…,xₕ and y₁,…,yₕ, both increasing, with no cross
comparisons. Choose one label from each parallel pair {xᵢ,yᵢ}. Here
s = 1. A candidate pair xᵢ,yⱼ with i < j fails independence over
the predecessors because yᵢ already precedes yⱼ. The reverse case
is symmetric and a parallel pair is dependent. Yet taking the whole
x chain first as reference and the whole y chain first in reality
gives deficit h. Even a random reference basis has expected deficit
at least h/2 on one of the two chain prefixes. Taking s disjoint
copies gives height h, switch size s and the analogous hs/2 bound.
This is a limitation on uniform prefix protection. The optimisation
itself takes one comparison per pair.

[Lean](../../LinearMatroid/SwingLayers.lean) proves the layer inequality and
telescopes it for arbitrary tight layers and local switch budgets.
The active refinements, examples and invocation of prefix repair are
written proofs.

## An equivalent test using two candidate answers

Call B compatible when it is greedy on some extension. Write Q(B)
for P closed together with the exchange arcs at B as above. Its linear
extensions are exactly the orders giving B. Necessity follows by
exchanging one pair. For sufficiency, each outsider's fundamental
circuit has its other labels earlier, and each basis label is independent
of earlier basis labels. So greedy produces B.

**Equivalence.** T is switchable exactly when there exist compatible
bases B and G such that

* T is contained in B minus G, and
* T is an antichain in both Q(B) and Q(G).

The two closures are taken **separately**. The union of their arcs
may have cycles. In particular this computes the maximum switch size
by maximising an ordinary graph independence number on disagreements.

In one direction take the early and late placements of T. Permuting
the block arbitrarily preserves each answer since the block wins in
full or loses in full, and every later rank test sees the same prefix
set. Thus neither closure orders a pair of T. Conversely any order
of an antichain extends to an order of the poset. For each x in T
put it last among T in Q(B) and first in Q(G). It wins in the former
order and loses in the latter. These are precisely the
[extremal witnesses](../lower-bounds/SWING.md#prefix-shattering-forces-a-simultaneous-switch)
giving a simultaneous switch, even though we started with possibly
different exterior orders.

## Price order of the mistakes

Fix a public compatible B and let G be the hidden greedy answer.
Write D = B minus G. For every antichain U of Q(B) inside D,
the order Q(G) restricted to U has width at most s by the equivalence.
Knowing G would therefore let us specify the true order on U with
at most |U| ceil(log₂(max(1,s))) bits. At every step choose one of
at most s minimal elements. For G minus B use the same argument
exchanging B and G.

For example suppose, after e omissions, Q(B) restricted to the mistakes
has height at most h. Send G and the omissions as masks. Divide the
remaining mistakes by sign and their longest chain length in Q(B)
restricted to the remainder. Send the list of group names in true
order and the minimal-element choices within each group. For fixed
h,s this is an O(n)-bit menu of lists. Use [hidden chain recovery](../lower-bounds/HIDDEN_CHAIN.md)
on the menu. Force the reference decisions outside the recovered
chain and scan the chain. This yields expected Hamming error at most
2(e+εn) for any fixed ε > 0 with expected linear comparisons.
The predictor does not know G or the omissions. The two sign classes
can also use separate height bounds and omission budgets.

This last test concerns actual mistakes. In contrast the exact
active-layer bound above charges even exchangeable insiders that
ultimately stay in the basis. A failure of the height test after e
omissions forces more than e/(h+1) vertex-disjoint chains of length
h+1 on the mistakes, by taking any maximal packing and deleting its
vertices. Disjointness here concerns the mistake vertices only.
The paths in the original graph witnessing comparability may overlap.

[Finite checks](../../scripts/check_swing.py) enumerate all compatible reference
bases and all ideals on the small fixtures. They check the active-layer
inequality, the membership and cardinality of each failed set and
the two-closure characterisation for every subset. The two-closure and
coding arguments are written proofs.
