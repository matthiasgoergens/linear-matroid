# Offline selection under DAG quotas

Represent each quota node by its support, the set of distinct leaves
reachable below it. A selected leaf counts once in **each** support
containing it, even if several paths reach it from the same node.
Supports can be computed before making any priority comparisons.
The Lean interface takes these supports as membership tests.

## When the 35n algorithm still works

For every two supports A and B require at least one of these regions
to be empty, relative to the ground set E.

* A ∩ B
* A ∖ B
* B ∖ A
* E ∖ (A ∪ B)

The first three alternatives are ordinary laminarity. The last permits
overlapping incomparable groups whose union covers E. This is the
compatibility condition for the splits {A, E ∖ A}.

Pick any pivot label. Replace each support containing the pivot by
its complement. Complementing one side permutes the four regions, so
some region is still empty. The pivot now belongs to neither support.
Consequently one of the first three regions is empty. This works
simultaneously for all pairs, giving a laminar instance.

For a selected set X of size k, |X ∩ (E ∖ A)| = k − |X ∩ A|.
A flipped interval [L,U] becomes [max(0,k−U), k−L]. If L > k,
encode an impossible interval. The arithmetic uses only counts.
The lower-quota solver is useful even if all original quotas were upper
bounds, since flipping an upper bound yields a lower bound.

[DagQuota.solve_correct](../../LinearMatroid/DagQuota.lean) proves the
35n bound and threshold dominance among feasible k-sets for every weak
order. For unknown k, [maximum_correct](../../LinearMatroid/DagQuota.lean)
assumes some feasible size exists. It checks sizes from n down using
[weight-free feasibility](../../LinearMatroid/TwoFeasible.lean) and runs
the optimiser once. The [metered version](../../LinearMatroid/RamCompatible.lean)
charges for every feasibility pass in its [polynomial step bound](RAM.md).

[DagDemo.lean](../../DagDemo.lean) has three teams and three departments.
Each department covers two teams and has capacity two. Every person
belongs to two departments. Summing capacities gives 2k ≤ 6. At size
three every team must contribute one person, so the optimal team
contains each team's highest priority label.

## A single shared leaf can make priorities insufficient

On E = {0,1,2,3} give {0,1} and {0,2} capacity one and E capacity two.
Label 0 is shared and label 3 is outside both small groups. All four
regions are nonempty.

| Weights in label order | Best pair | Weight |
|---|---|---:|
| 10, 6, 5, 2 | {0,3} | 12 |
| 8, 6, 5, 2 | {1,2} | 11 |

Both assignments give exactly the same strict comparison oracle.
[DagObstruction.no_solver](../../LinearMatroid/DagObstruction.lean) proves
that even an arbitrary function of that oracle cannot always return a
maximum-weight maximum-cardinality solution. The basis exchange
failure is visible in the same two pairs. Removing 3 from {0,3}
leaves 0, which cannot take either 1 or 2 as a partner.

This example is a four-leaf restriction of any pair with all four
regions present, taking one leaf per region and imposing the displayed
capacities. The result concerns a guarantee across choices of capacities
and restrictions. A particular system with incompatible supports may
still be easy, for example if its overlapping quotas are redundant.

## Another meaning of a DAG

One can instead let a selected item **choose one** upward path, using
one unit of capacity only along that path. Then a shared item can be
assigned to either parent. The negative example above relies on charging
both. Routing is a separate optimisation problem and is outside these
Lean theorems.
