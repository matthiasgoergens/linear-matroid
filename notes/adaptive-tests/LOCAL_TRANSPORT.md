# Routing greedy disagreements through arbitrary submodular tables

[Linear comparisons through sparse submodular tables](ROUTE_TIMES.md)
gives exact expected linear comparisons for O(n) bounded-arity,
bounded-width tables with unrestricted variable degrees. This includes
unions of arbitrary bounded-size matroids with O(n) total incidences.

[Adaptive comparisons](ADAPTIVE_BALLS.md#unions-with-strongly-base-orderable-operands)
remove the growth restriction for sparse unions with bounded-size
strongly base-orderable operands. The argument below allows arbitrary
operands.

Let a matroid rank have the presentation

    r(X) = min_Z Σ_i f_i((X ∪ Z) ∩ S_i).

Here X ranges over visible labels, Z over hidden bits, and each f_i is
a finite submodular function on a scope S_i of either kind of variable.
No acyclicity, monotonicity or representability of the tables is needed.
In particular they can be ranks of arbitrary matroids, including Vámos.
All comparisons are on the n visible weights, in a strict order with
public tie breaking. Other work is free.

**Routing theorem.** For any two orders, the greedy disagreements can be
paired fractionally by paths through the variable-table incidence graph.
Each unit goes from a winner only in the first order to one only in
the second. The two endpoints reverse order. Total flow through table i
is at most

    w_i = max over A ⊆ S_i of
          f_i(A) + f_i(S_i−A) − f_i(∅) − f_i(S_i).

In particular any collection of tables may be removed at cost at most
twice its total width in unpaired bits. These conclusions are simultaneous
for one routing. The proof uses neither a joint exchange in both bases
nor an interpretation of the tables as graph cuts.

**Comparison consequences.** Let H = 1 + log* n. For O(n) tables of
bounded arity, bounded width and bounded variable degree, we obtain

    n · 2^O(√log₂(2H))

expected comparisons for exact optimisation on every input. If at
most n · 2^O(t^α) visible pairs are at incidence distance at most t
for fixed α < 1, the bound is **linear**. See below for unbounded
degrees and an application to matroid union. Bounds also apply to duals
and minors at original size. These consequences use the existing
[radius schedule](RADIUS_SCHEDULE.md).

## 1. Give every variable a time in each order

For each visible prefix take the greatest minimising hidden set. These
sets are nested by submodularity, intersecting and uniting minimisers
at nested inputs. Permanently fix the bits already present at the empty
prefix and those still absent at the full prefix. Both extremes are
independent of order. This preserves the rank at every input and only
shrinks widths. Indeed splitting a scope into A,B with additional
fixed-in C and fixed-out D, the restricted width expression is

    f(AC)+f(BC)−f(C)−f(ABC)
      ≤ f(AC)+f(B)−f(∅)−f(ABC)
      ≤ f(ACD)+f(B)−f(∅)−f(ABCD)

by diminishing returns. Concatenation denotes disjoint union.

Subtract the new constant at the empty set in each table. These
constants sum to zero. Write F for the joint sum. The vector b given
by visible greedy bits and hidden zeros satisfies b(U) ≤ F(U) for
every joint set U by independence and the minimum formula. Equality
holds at the full set, and on the entire chain of prefix minimisers.
Give each variable its time of entry into this chain. Only hidden
variables can share a time with a visible label.

The vector b is a convex combination of joint greedy marginal vectors
for F. Indeed in any linear objective, sorting the coefficients in
decreasing order gives a greedy vector attaining the prefix upper
bounds and the prescribed total, hence at least the objective of b
by telescoping. Separation proves the assertion. We can require the
orders to refine entry times. Maximise the sum of all chain prefix
values first, then any proposed separating objective, using a sufficiently
large multiplier on the first objective. The greedy order then refines
times and attains all chain bounds, so still beats or ties b.

Use the same mixture on every table. This expresses b as the sum of
local vectors u_i supported on S_i. Repeat in the second order to get
v_i. Denote the two time maps by p,q. In each mixture every local
vector before averaging is greedy in a refinement of its own time map.
This argument allows many ties among the hidden variables.

## 2. Local transport

On a single table first take one strict refinement of each order.
For distinct x,y let A consist of the predecessors of x in the first
order together with the predecessors of y in the second. Send x → y

    f(A+x) − f(A) − f(A+x+y) + f(A+y).

This is nonnegative and vanishes unless x precedes y in the first
order and y precedes x in the second. The divergence at x is exactly
the first greedy marginal minus the second. To see this include the
diagonal term given by the same formula, possibly signed. Sum the row
in second order. The marginal of x telescopes from its first greedy
value to zero. Sum the column in first order for the second value.
The diagonal cancels. This is the submodular version of the
[inversion matching](../exchanges/INVERSION_MATCH.md).

Average these flows over the two mixtures, for example independently.
Every arc satisfies p(x) ≤ p(y) and q(y) ≤ q(x). Discard cycles and
shortcut paths within the table directly from positive to negative
divergence. These weak inequalities persist. The total sent is now
u_i(A)−v_i(A) for the positive set A. Since both vectors obey the
subset bounds and have total f_i(S_i), this is at most w_i.

## 3. Join the tables

Superpose the shortened flows. At hidden variables the divergence
vanishes. At visible ones it is precisely the difference of the two
greedy bits. Decompose into source-to-sink paths discarding cycles.
Each table traversal is a variable-table-variable step. Even on paths
through many tied times, p can only increase and q can only decrease.
Distinct visible endpoints have distinct times in each order, giving
strict inversion. This proves the theorem. Fractional paths suffice.
If one wants an integral pairing for a single additive distance, take
a minimum-cost perfect matching on the supported pairs, at cost no
greater than their fractional average.

With total width O(n), paths using more than t table traversals have
mass O(n/t). Hence agreement on visible comparisons at distance ≤ 2t
implies O(n/t) bit errors. Apply [radius repair](../repair/RADIUS_REPAIR.md) for
subexponential power growth, or the [stopped bound](ROUTE_TOLL.md)
for bounded degree. The same argument permits deleting tables of
total width O(n/t) separately at each scale before testing growth.

More generally assign a traversal through table i from x to y the cost

    2 + ⌈log₂(1+deg x)⌉ + ⌈log₂(1+|S_i|)⌉.

Starting at x one can specify stop or the next table and next variable
within those bits (allow one final bit to stop). Consequently cost t
reaches at most 2^(t+1) endpoints. If total routed cost is O(n) for
every pair of orders, the stopped bound still applies. One sufficient
budget sums w_i times the largest traversal cost in its table, ignoring
empty scopes.

## 4. An application beyond job assignments

Consider the union of arbitrary matroids N_i on supports S_i, even
overlapping, and let a_x count supports containing x. The stopped
bound applies whenever

    Σ_x log₂(2+a_x) + Σ_i w_i log₂(2+|S_i|) = O(n),

where w_i is the maximum connectivity of a bipartition in N_i,
at most its rank and its corank. Thus bounded-size operands need
only O(n) incidences, without a maximum degree assumption.

Use the union rank formula with a hidden copy z_x per label, one
rank table per operand on hidden copies and the two-variable term
[x present and z_x absent] per label. Original visible degrees are
one. The extra tables have width one. At any unfixed hidden variable
the local rank contributions in either mixture are nonnegative and
sum to at most one, because they balance the single extra term with
marginal in [−1,0]. Thus the total positive local divergence there
is at most one (the entire positive part of either local vector
totals at most one, and the single negative coordinate is determined
by that total). In detail, writing a,b for the nonnegative lists,
the outgoing amount is

    Σ_j (a_j−b_j)₊ + (Σ b_j−Σ a_j)₊ ≤ max(Σ a_j, Σ b_j).

So its degree toll is paid only once. Fixed variables were removed.
This gives the claimed budget. A union of rank-one operands recovers
the job incidence case. No assumption of strong base orderability is
made on higher-rank operands.

[Lean](../../LinearMatroid/LocalTransport.lean) checks the local crossed
square, its direction, transpose and telescoping row sum, and strict
endpoint reversal along weakly directed routes. Convex decomposition,
flow assembly and the comparison reduction are written arguments.
