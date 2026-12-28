# Matching disagreements by switching whole rows

[Three modes per row](THIRD_MODE.md) give loss at most 7k after k
exceptions under interval separation, with arbitrary group overlap.

Two possible orders can give quite different partitions into groups
of competing labels. How much do the groups have to agree? Here is
a robust answer when the comparisons separating groups come from
intervals on one chain. The test combines positions from the two
orders, switching all members of a row together.

## The theorem

Give each label two positions p and q on a **common line**, inducing
strict orders P and Q. Break ties consistently, or refine positions
to make all copies distinct. Let G,H be the greedy minimum bases of
the same matroid in these orders. Write d = |G minus H|.

Contract common winners and delete common losers. Set aside k
exceptional labels Z from the remaining ground set. Partition the
survivors in two ways, into rows and into columns. Require

* every fundamental exchange at G between survivors in different
  rows goes from a winner x to a loser y with
  max(p(x),q(x)) < min(p(y),q(y)),
* the same condition at H across columns.

For example give every label a raw interval on a common point
chain and take any two completions. At each optimum, erase the
exceptions and group together endpoints of every exchange with
overlapping intervals. The resulting components satisfy the
hypotheses. Cross-group exchanges can be arbitrarily numerous.

**Theorem.** If each column meets at most b rows, b ≥ 1, there are
at least

    d − (1+16b)k

disjoint pairs x in G minus H and y in H minus G outside Z, in the
same row and the same column, with p(x) < p(y) and q(y) < q(x).
One may interchange the two sides. Neither row nor column size
needs to be bounded.

This is a special case of the [robust matching question](DOT_CELLS.md)
in the sense of restricting the cross-group comparisons. Merely
having x before y in both orders does not justify mixing their
positions. In particular a general comparison transcript need not
give this separation.

## Fix exceptions two ways

Use the [one-sided reduction](REFIT.md). Fix Z according to G by
contracting its winners and deleting its losers. Recompute the Q
optimum. At most |Z ∩ G| additional labels of H can be lost by
contraction, and deletion of members of H loses only those members.
So at most k members of H disappear. Contract the new common
winners and delete the new common losers. In terms of the original
complementary bases this sets aside I from G and J from H, with
|I| = |J| = t ≤ k and Z contained in their union. Write X,Y for
the respective survivors and U for their union.

On U take A by contracting I and deleting J, and B by contracting J
and deleting I. In A the P and Q optima are X and Y. In B the Q
optimum is Y. The exchange graphs at X in A and Y in B are induced
from the two originals, so the separation conditions persist.
Both minors have rank d−t. On **any common order**, the two greedy
answers differ in at most 2w membership bits, where

    w = rank_M(U) − (d−t) ≤ t.

Indeed both answers are subsets of the greedy answer of the
restriction to U. Contraction only adds predecessors to each rank
test. Here M denotes the matroid after removing the original
common decisions.

## A synthetic order with a known answer

Colour any rows red. Give red labels their q positions and all
others their p positions. In this order the A answer is exactly

    Y in red rows, X elsewhere.                              (1)

At X all exchanges across rows still point forward. The
[zero crossing lemma](IMPROVING_CUTS.md) therefore computes each
row independently by contracting exterior X and deleting exterior
Y. Within a row the order is either P or Q. Apply the same lemma
on the two unmixed orders to obtain (1).

Likewise B decomposes by columns for every such test, now using
the basis Y. Its answers on the baseline P and on the mixed
order are within 2w bits each of the respective A answers.
These tests are mathematical comparisons of hypothetical orders.
They use no information about the true input.

## Isolating a cell

Call a row-column intersection a cell. Let its loss be the number
of its X labels left unmatched by a maximum matching to its Y
labels using actual P,Q inversions within that cell. These local
matchings can all be combined.

A column with exactly one red row isolates its red cell. We claim

    sum of losses in isolated cells ≤ 4w.                   (2)

In each such column, compare the B answers at P and at the mixed
order. They are greedy answers of the same column minor. Match
all departing winners to arriving winners by
[inversions](EXCHANGE_PACKING.md). Each X label in the red cell
should depart by (1). If it fails to depart, charge its incorrect
membership in one of the two B answers. For a departing X, its
partner should be a Y in the red cell. Any other partner is an
incorrect arrival, since only the red Y labels should arrive.
Charge the partner's incorrect membership. These charges are on
distinct labels since a departure cannot be an arrival.

All retained pairs are actual inversions within the cell because
both endpoints use p at baseline and q in the test. This proves
(2) by adding the two discrepancy bounds over the disjoint columns.

Select each row independently with probability 1/(2b). Conditional
on selecting a cell's row, the union bound gives probability at
least 1/2 that no other row in its column is selected. Each unit
of loss thus contributes at least 1/(4b) in expectation to (2).
The total loss is at most 16bw. Adding t proves the theorem.

More locally, for any threshold b the same argument bounds the
loss in just the columns meeting at most b rows by 16bw. We can
ignore other columns without removing their labels from the scans.

## Consequence for prediction on arbitrary matroids

Fix a comparison history, raw intervals, and any posterior on
compatible orders. Allow a private set of exceptions and partition
for each order satisfying the interval condition above. Suppose
each group has size at most b and the expected exception count
is e. Further suppose each still incomparable pair shares a group
with posterior probability at most η. For two independent posterior
draws,

    E |G minus H| ≤ 2(1+16b)e + n(b−1)η/2.                 (3)

Use the union of the exception sets and restrict both partitions.
Every matched inversion must be incomparable. Given the first
draw there are at most n(b−1)/2 same-group pairs, each repeated
in the second draw with probability at most η. This proves (3).
In particular there is a single basis with at most this expected
prediction error, found by free enumeration. No group identities
need be communicated to the solver.

For a fixed initial law of groups, one can compare any currently
incomparable pair whose posterior chance exceeds η, updating after
each comparison. The expected comparison count is at most
n(b−1)/(2η), since a tested pair never repeats and the total
number of true same-group hits is bounded on every run. The bound
on mean exceptions survives by total expectation. The groups can
be fixed before these tests even if later probes narrow intervals.

The remaining cost is obtaining the initial interval separation
outside few exceptions. This is a sufficient condition with a
possibly expensive preparation. For a single request one can also
use [nominations](../certificates/NOMINATION.md) when many rows have
few outstanding exchanges. The matching conclusion gives additional
information about how two private partitions can differ.

[Lean](../../LinearMatroid/HybridCells.lean) checks the mixed-position
inequality, extraction of a genuine inversion or a charged endpoint,
local loss arithmetic and the isolation average via the weighted
coin enumeration of WindowSample. The minor construction, simultaneous
matching and posterior application are written arguments.
