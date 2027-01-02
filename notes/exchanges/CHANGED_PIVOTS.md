# Exchange certified labels without following their nominations

[Two copies and a projection](PIVOT_SCREEN.md) allow all pairs of changed contacts to overlap, with a directional bound at common labels.

[Pairing repeated nominations](PIVOT_ENDPOINTS.md) removes the repeated charge for common labels touching just one change and gives a linear bound under a sparsity condition on double attachments.

The [star example](STAR_PARTNERS.md) is easy when the fundamental
graph on changed labels is a matching. What if each changed label
has two changed neighbours? The answer below costs expected
O(n log₂(2 + log* n)) comparisons on a **single input** with that
property, including the cost of discovering changes. There is a
linear bound when the components are small, or when too few
unchanged labels are attached to large components to matter.
There is no hypothesis on other weight orders or reference bases.

## The algorithm

Minimise in a strict order. Fix a reference basis B, write G for the
unknown answer, and draw the fundamental graph at B. Its rows are B,
its columns the outsiders. Edge xy means B−x+y is a basis. For analysis
only, colour the rows X = B−G and columns Y = G−B. Call the graph
induced by X,Y the difference graph. Write k = |X| = |Y|.

In one round do the following.

1. Find each row's minimum and each column's maximum among itself and
   its neighbours. These [batched extrema](../../THEORY.md#verification-and-sampling)
   cost expected O(m) comparisons on m remaining labels. Every minimum
   wins by the cocircuit rule and every maximum loses by the circuit
   rule. Collect all rows returned as maxima in U and all columns
   returned as minima in V. Thus U ⊆ X and V ⊆ Y. Each changed label
   has a neighbour in the opposite certified set since it cannot
   nominate itself. If U is empty, return B.
2. Over the contraction of B−U, choose a maximal independent subset S
   of V. Extend S to a basis using rows of U. Write T for the rows
   omitted. This is unweighted work. The lifted basis is B−T+S.
3. Contract S, delete T and continue with the surviving reference rows.
   Also contract rows that nominated themselves and delete columns
   that nominated themselves. Record contracted labels for the answer.

Both the answer and the new basis contain everything contracted and
avoid everything deleted. Thus optimality lifts exactly. In particular
**we can forget the nomination partners**. We need neither a reciprocal
pairing nor the two projection identities of a [stable batch](STABLE_PIVOTS.md).
The rank test in step 2 finds the largest feasible exchange between U
and V. To realise it sequentially, insert any remaining member of S.
Its circuit contains a remaining member of T since the target basis
is independent. Exchange those two and repeat.

## Two covers give progress

Suppose every changed row has at most a changed neighbours and every
changed column at most b. Then the number s = |S| of pivots satisfies

    k ≤ a |U| ≤ a b s.

Indeed U covers Y by the maxima. Every row u of U has a neighbour v
in V by its minimum. S spans v over B−U. If no member of S touched u,
all of S would be spanned by B−u, forcing v into that same hyperplane,
a contradiction. Thus S covers U. This argument even allows different
degree bounds for the two covers, measured just on U × Y and U × S.

Every difference component gets at least one pivot. To see why the
components have equal shore sizes, contract the common winners and
delete the common losers **in the analysis only**. The two shores
are now disjoint bases with unchanged mutual incidences. The rows
of each component span its independent columns, and the totals agree.

## Why the degree-two bound survives

In a single pivot xy the new adjacency of another row u and column v
can differ from its old value only if both uy and xv were edges.
Contract the rows other than x,u. In the resulting rank-two matroid
x,u form a basis and y can replace x. If uy was absent, y is parallel
to x. If xv was absent, v is a loop or parallel to u. In either case
replacing x by y preserves the independence test of the other pair
{x,v} versus {y,v}.

Only changed labels are pivoted. Removing certified common labels in
step 3 just induces a subgraph. Hence no pivot joins different original
difference components. If changed rows have degree at most two, any
surviving changed row gaining a neighbour loses y and gains at most
one other neighbour of x. The same proof works independently for
columns. Thus with both bounds two, each round leaves at most 3k/4
errors per shore, even within each original component.

Let H = 1 + log* n, L = ⌈H log₂(2H)⌉ and P = L(1 + log₂ L).
After ⌈log base 4/3 of P⌉ rounds the residual reference has at most
n/P wrong membership bits. Finish by [prediction repair](../repair/SAMPLE_POTENTIAL.md)
using the [general solver](../general/FUTURE_TREES.md). Its expected
bill is O(n + P times the remaining bit errors), hence O(n) here.
The rounds cost O(n log₂(2H)). No promise test is needed. Repair is
exact regardless of error and we can interleave the general solver
to cap the expected cost at O(nL) on all inputs.

## A linear regime with unbounded components

For each common label z let h(z) be the largest number of rows in
any original difference component adjacent to z, zero for none.
A pivot can create a new such adjacency only within a component
already touching z, by the same rank-two argument. Once those
components disappear, z must nominate itself in the next round.
Indeed a common row nominating a column would certify a changed
column, and dually for a common column.

Without degree assumptions a component of size h per shore lasts
at most h rounds. Running to completion therefore costs expected

    O(n + Σ_components h² + Σ_common z h(z)).

In particular bounded component size suffices for linear cost
regardless of all degrees to common labels. With degree at most two
on both changed shores, the total number of changed label visits is
at most 8k by geometric decay. Each component lasts O(log₂(1+h))
rounds. So running to completion costs expected

    O(n + Σ_common z log₂(1+h(z))).

Combining this accounting with the repair cutoff above gives

    O(n + Σ_common z min(log₂(1+h(z)), log₂(2H))).

For example O(n/log₂(2H)) common labels suffice for linear cost even
when one path contains all changes. All these bounds count weight
comparisons alone.

## Why a constant number of rounds is too much to expect

Take k = 2^q−1, q ≥ 1. Over the binary field use unit rows x_i
and columns y_i = x_i + x_(i+1) for i < k, with y_k = x_k.
All columns precede all rows, so the triangular column basis wins.
Among columns prefer smaller 2-adic valuation of i, and among rows
make smaller valuation dearer. Break ties by index.

Precisely the odd indices on both shores are nominated. They can all
pivot, and the remaining matrix is the same bidiagonal path on even
indices. Indeed eliminating odd i links its preceding column to its
following row where both exist. Halving the indices restores the
orders. Thus even maximum certified batches take q rounds, but the
algorithm spends only linear expected comparisons here. This is a
limitation of the round count, not a comparison lower bound.

The remaining question is whether we can avoid revisiting common
labels attached to a long path, without knowing which labels they are.

## Formal scope

[ChangedPivots.lean](../../LinearMatroid/ChangedPivots.lean) proves
the spanning hit from rank axioms, both finite cover counts, degree
preservation given the pivot fill rule and the geometric recurrence.
The matroid algorithm, rank-two rule, component accounting, path
example and comparison bounds above are written proofs.
