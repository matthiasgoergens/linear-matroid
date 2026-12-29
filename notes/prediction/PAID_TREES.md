# A local test for linear comparisons

[The power potential](POWER_SURPLUS.md) improves the seed charge in this test above half rank.

Minimise with strict prices. All structural search is free. Use the
promise family of the [surplus game](SURPLUS_GAME.md), fixing its
parameters once and for all. Here is a version with **no errors, no
posterior estimates at the leaves and no need to identify an original
basis member**. It also gives an explicit target for a lower bound.

## A test using only the comparison poset

Let P be the transitive closure of the comparisons, and P(x) the
strict predecessors of x. For any seed C put

    s(C) = 2r(C) − |C|,
    m_d(P,C) = number of x outside C for which
               x ∈ cl(C ∪ P(x) ∪ L_x) for some list L_x
               of at most d labels outside C ∪ {x}.

Both quantities are free. At d = 0 we count exactly the certain losers
in M/C over **all** linear extensions. Indeed x can be placed immediately
after its predecessors. The prior may exclude some of these extensions.

For an integer d ≥ 0 let k = d+2, j = ceil(log₂(2k)) and put

    a_d = exp(−1−d/2) / (2(2d+1)),
    p_d = 1/(2kj(d+1)).
    V_d(P) = max_C [a_d m_d(P,C) − s(C)].

At d = 0 one can instead use a₀ = 1. In every case V is nonnegative.

**Criterion.** For any one fixed d, universal exact expected linear
comparisons are equivalent to the following. For some absolute t > 0,
on every promised matroid under every prior there is a comparison
strategy stopping after c comparisons with

    E V_d(P) > t E c.                                        (1)

A linear solver can expose the entire answer. Every loser is then
certain even over all linear extensions, since we can fix coins of
a universally correct comparison tree (there are finitely many
orders). Average over the coins to choose a tree for the prior. Use
C empty and the lower bound n/8 on the number of losers.

Conversely, after the strategy stops we show how to earn at least
V_d(P) **net of additional comparisons at price p_d**, using only
certified projected losers. Apply the surplus game at min(t,p_d).
For d = 0 this is immediate. The value of d > 0 is that merely
having short lists suffices, regardless of overlap or ground set size.
One can also take the best of finitely many d at the minimum price.

## How two lists can share a loser

First suppose in some projection we have s targets with lists of
size at most d. No target occurs in any list. Each blocker occurs
in at most two lists. Predecessors have no such restrictions.
Shrink each list to be inclusion-minimal with its predecessors fixed.
By exchange each listed blocker is spanned by the target, its
predecessors and the rest of its list.

Make a graph on targets. A blocker shared by two targets is an edge
between them. Private blockers and the targets themselves are loops
at their respective vertices. Edges retain distinct labels. We will
mark edges only after proving their labels lose. Initially mark none.

An active component is a tree of marked edges, including an isolated
vertex. Other components have as many marked edges as vertices.
In one round every active tree nominates one fresh loser.

* Find its dearest target x. Put all its other targets and **all**
  predecessors of targets in the tree into A. They are cheaper than x.
* Let U be all unmarked blockers incident to the tree. Then A ∪ U
  spans x. Root the tree at x. Working up from the leaves, restore
  each edge to its parent by the exchange implication above. All the
  other blockers at that vertex are now available. Finally apply the
  root's span. A marked label also occurring in A causes no problem.
* Shrink U again to a minimal subset with A fixed. Nominate the
  maximum of x and this subset. If it is x, it loses by span.
  Otherwise it loses by exchange, since x and all the other required
  labels are cheaper. Only these two maximum searches use comparisons.

Mark all distinct nominations simultaneously. In each new component
assign each new mark to one old tree that nominated it. This is an
injection, so the edge count never exceeds the vertex count. The
difference between vertices and marks is exactly the number of active
trees. Each fresh mark received at most two nominations, so the
difference at least halves each round. After j rounds we have

    distinct certified losers ≥ (1 − 2^(−j))s,
    comparisons ≤ j(d+1)s.

Indeed each round scans at most s targets and ds list entries.
No basis hypothesis is needed. The [transpose forest algorithm](../graphic/TRANSPOSE_FOREST.md)
solves a different task, recovering the whole optimum when the rows
form a basis. Here the ambient matroid can be enormous.

## Arbitrary overlap

Work in M/C. Choose a list for each of the m counted targets, omitting
predecessors. Join two targets if either lists the other. Every induced
subgraph has average degree at most 2d, so successive low-degree removal
and reverse greedy colouring give an independent class X of size at
least m/(2d+1). Now no target in X is a blocker for X.

For S ⊆ X let H be the blockers named by at least three members of S.
Apply the [third clock inequality](../certificates/THIRD_CLOCK.md)
to this bipartite incidence graph at λ = 1+2/k. By free search choose

    |S| − λ|H| ≥ |X| exp(−λd/2) ≥ |X| exp(−1−d/2).

Contract H too. This raises the seed cost by at most |H|. The remaining
lists still witness span, with contracted labels omitted. Use the tree
algorithm on S. Its losses less the extra seed cost and comparison bill
at p_d are at least

    (1−1/k)|S| − |H| ≥ (1−1/k)(|S| − λ|H|) ≥ a_d m.

Here (1−1/k)λ ≥ 1. Crucially, the comparison bill is local even if
the useful gain is tiny compared with n.

## What would certify a negative answer?

Use d = 0 with a₀ = 1. For arbitrarily small t > 0 give a promised
matroid, a probability mass on orders, and a nonnegative budget B(P)
for each poset, zero at the empty relation. Let μ(P) be the mass of
its extensions. Require

    B(P) ≥ μ(P) V₀(P),
    B(P) + t μ(P) ≥ B(P with x < y) + B(P with y < x)

for every incomparable pair, closing both children transitively.
These are linear inequalities with known coefficients for fixed t.
The second inequality allows information gained early to pay off much
later. A bound just on the first comparison would miss this.

Summing over any strategy tree rules out (1). Conversely, if (1)
fails, set B(P) to the best remaining expected terminal value less
future costs, multiplied by μ(P), zero on null states. Backward
induction gives the inequalities and the root value is zero by
abstention. Thus a family of such budgets is necessary and sufficient
for a negative answer. At t ≤ p_d every such budget must also dominate
μ(P)V_d(P), by running the local construction before stopping.

In particular on a hard instance, already at the empty relation,
for **every** C the number of labels in circuits of size ≤ d+1 in M/C
is at most s(C)/a_d whenever t ≤ p_d. High girth of M by itself
says little about these contractions. The open step is to beat the
budget on every prior or construct budgets that survive every query.

[Lean](../../LinearMatroid/PaidTrees.lean) verifies displacement, rank
elimination given a leaf restoration order, the nomination step and
the halving arithmetic. Graph bookkeeping, clocks and the strategy
equivalence are written proofs.
