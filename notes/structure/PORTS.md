# Passing unordered candidates between matroids

[Arbitrary branching](PORT_BRANCH.md) costs O(n (A + log₂(k+2)))
comparisons for slot substitution trees with local minor solver
rate A and slot-group connectivity at most k in each endpoint.
Binary endpoints always give k = 1.

[Large local matroids on a tree](PORT_TREE.md) give an
O(n (A + log₂(d+2))) comparison bound for local solver rate A
and at most d incident bits. This handles long chains of slot
substitutions without charging the forwarding volume.

A graph can offer a whole set of edges to a quota tree. Can the
quota tree in turn feed a graph? Here is a sufficient condition,
including a way to measure how much the repeated handoffs cost.
It extends [block substitution](QUOTIENTS.md) to arbitrary parent
matroids with interchangeable slots. The two-terminal calculation
in [the spider algorithm](../boundaries/SPOKES.md) is the one-slot example.

## One substitution

A parent matroid has private elements B and g extra elements called
slots. Every permutation of the slots fixing B must preserve rank.
Write p(Y,i) for the rank of Y ⊆ B together with any i slots, using
all slots if i > g.

On a disjoint set A a child supplies a matroid quotient pair Q ≤ L.
Write q and l for their ranks. Thus b(X) = l(X) − q(X) is monotone
in X, and require b(A) = g. The slots disappear. On A ∪ B put

    r(X ∪ Y) = q(X) + p(Y, b(X)),     X ⊆ A, Y ⊆ B.

**Theorem.** This is a matroid. To optimise it, take the child's
lower greedy basis permanently and give each member of its upper
greedy basis outside the lower one a different slot **in any order**.
Solve the parent with each slot inheriting its occupant's priority.
Return the permanent choices and the decoded parent choices.

For intuition, in a basis the child must span Q and be independent
in L. Its number of elements beyond rank Q is the number of slots
used by the parent basis. These conditions are also sufficient.
Indeed full rank requires q(X) = q(A) and full parent rank. Equality
of rank and size requires equality in both inequalities

    q(X) + p(Y,b(X)) ≤ l(X) + |Y| ≤ |X| + |Y|.

### Rank proof

The private marginal is a parent marginal. For an incoming child
element exactly three types of rank increment are possible.

| Δq | Δl | Expanded increment |
|---|---|---|
| 1 | 1 | 1 |
| 0 | 1 | p(Y,b+1) − p(Y,b) |
| 0 | 0 | 0 |

As the prior set grows, the type can only move down this table.
The middle increment decreases weakly too. Compare nested sets
of slots with the same fresh slot added to both, using symmetry.
At saturation the increment is zero. The same nested-set argument
works for private elements. This gives diminishing returns, unit
increments and empty rank zero.

If the parent has two endpoints forming a quotient pair with the
same slot symmetry, expand both. Their rank difference equals the
parent difference evaluated on Y with the first b(X) slots. Those
arguments are nested under inclusion, so the quotient property
survives. Further disjoint groups of interchangeable slots retain
their symmetry, allowing repeated substitution.

### Why sorting disappears

Break ties by original label throughout. Consider an arbitrary
prefix in decreasing order, solely for the proof. Greedy selected
q(X) lower elements and l(X) upper elements from the child prefix X.
The lower choices are nested in the upper ones by the first row of
the table. Thus precisely b(X) occupied slots appear in the induced
parent prefix. Regardless of their names the number of returned
elements so far is exactly r(X ∪ Y). Taking differences between
successive prefixes proves equality of the actual greedy sets.

The symmetry matters. With a free two-element child over a zero
lower endpoint, a parent having one coloop slot and one loop slot
would blindly select the occupant of the first slot. Exchanging the
two labels changes the answer. This illustrates why arbitrary
graph edges cannot serve as slots for a single unordered batch.

## Mixing algorithms

Use a tree of these substitutions. A node has private labels and
one group of slots per child. It supplies a quotient pair on that
local ground set (at the root a single matroid suffices). Examples:

* In a graph delete a specified set of additional edges for L and
  contract them for Q. The graphic rank formula or diminishing
  returns gives the quotient inequality. The gap can be arbitrarily
  large. Parallel edges can receive an unordered batch. Edges of a
  subdivided path can also receive one if its interior has degree
  two in both graphs, since every circuit using one uses all.
  Single slots can be anywhere.
* In a quota tree use the lower and upper endpoint problems of an
  open heap. Slots placed together under exactly the same constraints
  are interchangeable. A quota node can therefore receive several
  graphs, and its live items can themselves occupy a path in a graph.

Compute both local greedy sets once per node. Previously permanent
labels can stay in a separate output list. They occur in both
expanded endpoints and cancel from their difference. Induction
therefore gives the exact root basis. If each local solver takes at
most C comparisons per local element for both answers, the total is

    C (n + sum of g_v over nonroot nodes v).

Here n counts original labels. Every slot is counted once at its
parent. The quota bound follows from [the direct solver](../heaps/DIRECT.md)
run twice, and the graphic bound from
[Khanna, Putterman and Song](https://arxiv.org/pdf/2611.31187)
or in expectation from randomized MST. For randomized calls take
conditional expectations given earlier answers and use fresh coins.

This is linear in n whenever the total number of slots is O(n).
For example charge each outgoing batch to at least as many private
labels at its sender. This permits unbounded depth and unbounded
individual gaps. A long chain forwarding the same large batch does
not satisfy that accounting. The [tree algorithm](PORT_TREE.md)
removes this difficulty for bounded branching when the same
local rate applies to endpoint minors.

## A separation and a large cut

Take L graphic on K4 and Q obtained by identifying three vertices
(contract two additional edges). The ranks are 3 and 1. Use a
uniform rank-two parent with two slots and two private elements.

* Restricting to the graph recovers L since both slots fit. K4
  cannot be presented by a tree of interval quotas. At size three
  turn each lower bound into an upper bound on its complement.
  To exclude a triangle, a valid bound must be on exactly that
  triangle. Every proper subset of the triangle extends to a tree,
  and every strict superset contains a tree. But two different
  triangles give crossing bipartitions (all four intersections
  nonempty), impossible for two tree nodes even after complementing.
  Restricting quota constraints to the remaining labels preserves
  laminarity when deleted elements can all be omitted from a basis,
  as here.
* Contract a lower basis edge and keep two further graph edges
  extending it to a tree, together with the two private elements.
  The formula yields U(2,4). In dimension two over the binary field
  there are only three nonzero vectors, so this minor rules out
  binary, hence graphic, representation.

More generally use a uniform rank-g parent with g private elements
and g slots. The connectivity across the child cut is exactly
l(A) + g − (q(A)+g) = g. Thus even the actual cut connectivity can
grow linearly while the comparison count stays linear.

## Checks and scope

[Ports.lean](../../LinearMatroid/Ports.lean) builds a Rank from a child
quotient and the scalar parent axioms above, proves the child greedy
step and proves monotonicity of the expanded rank difference.
The derivation of the scalar axioms from permutation symmetry, the
tree algorithm, its accounting and the examples are written proofs.
[scripts/check_ports.py](../../scripts/check_ports.py) checks graphic children with quota
parents, including every assignment of live elements to slots for
each tested order. No classification or priority claim is intended.
