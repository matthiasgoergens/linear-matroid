# Passing deadlines along a maximum spanning tree

[Deadline probes](DEADLINE_PROBE.md) allow arbitrarily many predecessor rows for a specified pair of coordinates.

The [third-neighbour pass](THIRD_DEADLINE.md) moves a row earlier
when it sees too many cheap columns. Two such rows may have almost
the same contacts. Using one as a predecessor can let the other keep
a much later price. We can choose the direction of these dependencies
*after* learning which rows are useful, even on cyclic graphs.

## Statement

Minimise with strict prices p. Let B be the reference basis (rows),
O its complement (columns), G the optimum, X = B−G and Y = G−B.
Use the **dual** for all spans below, so O is a basis.

Supply any list of m links. A link joins rows x and z with a set
S ⊆ O such that

    x ∈ cl(S + z),    z ∈ cl(S + x).

For example any dual circuit containing just those two rows works
with the remaining members as S. In binary basis coordinates use the
symmetric difference of the rows' supports. Links need no comparisons
to validate. They may be chosen using the unweighted matroid or any
previous comparison results. Charge separately for preparation.

**Theorem.** In expected O(n+m) comparisons we can certify a superset
of the original column reports. This includes the strongest reports
obtainable by propagating the deadlines below along any paths of
supplied links. With linear lists in both orientations the
[matching and repair bound](THIRD_DEADLINE.md#how-many-changes-can-it-miss)
holds with a smaller or equal matching parameter. There is no bound
on support sizes or dependency depth.

## Capacities

Let q(S) be the third cheapest price in S, infinity if |S| < 3.
Create a source and join it directly to every row x with capacity

    min(p(x), q(Sₓ)),

where Sₓ is the fundamental support of x on O. Give link xz capacity

    min(p(x), p(z), q(S)).

All capacities are original prices. Three batches of
[shared minima](../../THEORY.md#verification-and-sampling) give these
values in expected O(n+m) comparisons. Retain the two cheapest
members of each support too, or all if fewer. No support is sorted.

Find a maximum spanning tree rooted at the source. Let d(x) be the
minimum capacity on the tree path to x. Thus d(x) ≤ p(x). It is the
largest possible bottleneck on any source path. Indeed remove a
lightest edge of the tree path. Every alternative path crosses the
resulting cut, where no edge can be heavier than the removed edge.
This proves simultaneous optimality, even if the separately desired
paths would have imposed cyclic dependencies. A traversal computes
all minima in linear comparisons. Ties can be broken publicly.
In particular d(x) is at least the direct deadline.

## Solving at the later prices

Give rows prices d, keeping columns fixed. Maximise in the dual.
At equal prices process the column first, then rows in increasing
tree depth, breaking further ties publicly. For each row use its
incoming tree edge and the corresponding S. All but at most two
coordinates of S have price at least d(x), hence are predecessors.
We need not identify which coordinates tie. Just use S minus its
first two members as known predecessors. If the parent is a row,
it is also a predecessor, since its deadline is at least d(x).
The spanning condition therefore supplies two endpoints modulo
known predecessors. Use the [two-forest algorithm](../graphic/PREDECESSOR_FOREST.md)
on O, shrinking endpoints by unweighted tests. Complement its answer.

In primal order this puts rows first in ties. Recover the columns
that would win going first in their groups by the
[tied exchanges](THIRD_DEADLINE.md#one-solve-and-unweighted-exchanges).
All prices refer to original labels, so equality of price sources
is public. The reports are sound because we moved rows only earlier.
Later deadlines only remove rows from a column's strict predecessor
set, so they preserve every previous column report. Adding links
can never hurt. The output includes all winners achievable using
any forest of these direct and pair explanations with deadlines
bounded by the corresponding path capacities.

For the matching bound retain an exchange G−y+x with x in X and
y in Y only when d(x) < p(y). Every missed column must be paired
to such a row by the same feasible inversion matching as before.
Repeat in reversed dual and toggle all reports in B. If the two
maximum matching sizes sum to s, this mask has at most s errors.
Writing H = 1 + log* n and L = H log₂(2H), exact repair costs
expected O(n + s L log₂(2L)) additional comparisons.

## From three reports to every change

Over the binary field take [I | A] with A the k by k lower triangular
matrix of ones on and below the diagonal, k ≥ 4. Price the columns
first in increasing index order, then the unit rows in increasing
index order. Triangularity makes all columns winners.

Direct deadlines put rows 3 through k immediately after column 3.
The first three columns together with those rows already span the
ground set (project onto the first two coordinates), so exactly three
columns are reported. In the reversed dual the same happens after
reversing indices and transposing.

Join consecutive rows. Row 1 has singleton support, and consecutive
supports differ by one coordinate. The source path through row 1
therefore reaches every row at prices higher than every column.
All k columns are reported. The reversed chain gives the other
orientation as well. This illustrates the gain over direct deadlines
on a specified reference, without claiming a hard optimisation
instance. The child may originally be dearer than the parent, so
the original order alone would not justify that parent in the dual.

## Checks and limits

[Lean](../../LinearMatroid/DeadlineTree.lean) proves that local
bottleneck inequalities dominate all paths, that decreasing parent
depth gives attaining paths, the spanning implication, and
monotonicity of reports. The maximum spanning tree cut argument and
the assembly with the forest and tie algorithms are written proofs.

The [binary checker](../../scripts/check_deadline_tree.py) actually
changes coordinates using parent rows and computes the dual answer
on vectors of weight at most two. It checks against greedy in both
tie orders and against the direct reports. It sorts for the forest
calls and the oracle. It passed 184,320 two-row cases with four
columns, 10,000 random cases and chain sizes 4 through 40. Among the
random cases 620 gave a strict improvement, totalling 676 extra
column reports. The two-row cases gave none.

Choosing links is still open. Even all binary pairs can stall. If
all row supports and all pairwise differences have at least three
members in a short initial segment of O, no source path escapes
that segment when all rows come later. A relation involving several
predecessors can cancel a common part that no pair can cancel.
