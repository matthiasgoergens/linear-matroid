# Shrink in a measure chosen after the comparisons

A bracket may shrink by a factor of a million and still contain
every rank we care about. For instance, perhaps all the uncertainty
is concentrated in a few short runs. We can insist on shrinkage
**counting only those ranks**, without telling the algorithm where
they are. We may even choose the runs after the comparisons.

## Two guarantees

Take H = 1 + log* n, integer K ≥ 1 and 0 < ε ≤ 1. Use the
[forest list](FOREST_LISTS.md) setting of a public menu of at most
2^C directed bipartite graphs on n labels. In a true entry each
arrow points from cheaper to dearer. Use C = n for all candidate
bases of a matroid, with their fundamental exchanges.

* **Growing chain.** In any prescribed processing order, spend
  O((n+C)/ε + n log₂(2HK)) deterministic weight comparisons.
  For every true graph and every nonnegative finite measure μ
  on the n actual ranks, remove at most εn labels. Every remaining
  uncertified edge has both ends omitted. Its later rank bracket B
  is strictly interior to its earlier bracket A and satisfies

      K μ(B) ≤ μ(A),   strictly if μ(A) > 0.

* **Fixed chain.** In the [radius theorem](FOREST_RADIUS.md) with
  O(n) slots and r rounds, keep its entire conclusion and cost
  O(r ((n+C)/ε + n log₂(2rHK))). Additionally enforce the displayed
  inequality for every nonsingleton B = Iⱼ(t) against A = Iⱼ₋₁(s)
  on every remaining uncertified edge, in both directions. Here μ
  is any measure on slots. The same removal works across the rounds.
  For a longer chain use the theorem on its O(n) initial cells and
  sum masses in each cell. A singleton cell is exempt, as is a
  singleton slot in the uncoarsened version.

Both retain ordinary cardinality shrinkage too. There is one run
for all measures. **The removal can depend on the measure** and
the graph. This qualification matters even for a point mass.
The algorithm gets neither as input. We count only comparisons.

For example, choose any subset S of labels in hindsight and put
unit mass on their ranks. Along a surviving chronological path
of h edges ending at a member of S, the first bracket contains
more than K^h members of S for h positive. On a fixed chain put
those units at their slots, counting multiplicities. Along a walk
of length h ≤ r starting at such a member with nonsingleton Iₕ,
the far end's initial interval contains more than K^h units.
Induct along the walk as in the radius theorem. Every intermediate
interval contains the starting interval and stays nonsingleton.

In particular, take any hindsight collection of disjoint pairs
of unresolved exchanges in the growing-chain result. If each
earlier bracket contains at most K **later endpoints of the
collection**, there are at most εn pairs. Use those later endpoints
as S. Even a different collection on the same run gets the bound.
One may also take just the pairs violating the desired count since
discarding pairs only reduces the counts. The ordinary length
test alone would allow all the other ranks to be irrelevant filler.

## One binary tree is enough

Here is the stronger combinatorial guarantee used in the proof.
Pick **any** priority permutation of the ordered sites (ranks or
slots). Split each interval at its first site by priority, then
split both remaining intervals in the same fashion. Put

    d = 2 + ⌈log₂ K⌉.

Outside the exceptions, B in the theorem avoids all split sites
in the first d levels of the local tree on A. The priority order
can be chosen after the run. This statement gives one removal for
that order. We do not send the permutation.

Store just the shape of the global binary tree of these splits,
using one bit per node and one per empty child in preorder. Inorder
restores the site names. For a local interval, descend past roots
outside it, always into the child containing it. The first root in
the interval has first priority there. Repeat to recover the local
splits. This costs 2N+1 bits for N sites regardless of the number
of intervals. There are fewer than 4K split sites per interval.

Append the shape to the hidden tape in the two forest proofs.
Add these sites to each old endpoint and ordinary grid list.
In the growing-chain case the insertion tree already supplies
the actual ranks of earlier chain members. Thus all extra sites
are available at the same time as the old grid. In the fixed case
each round's extra sites are available before its probes.

For clarity, count a failure of avoidance as a bad incidence too.
If B contains the source value then a new failure supplies a grid
point inside B by definition. For an old failure use the old grid
argument. In either case B contains both endpoint values, hence the
list price. Its predecessor or successor among the enlarged grids
is in B. The [online merge bound](FOREST_LISTS.md#3-a-logarithmic-cost-for-fine-grids)
still costs O(t log₂(K+2)) bits for t selected hits, since the
number of insertions only grew by a constant factor in the bound.
The static merge in each fixed-chain round works identically.
The extra O(n) shape bits are paid once. The same weighted tests
therefore bound distinct hit targets with the stated budgets.

After removing them the final row searches need to recognise the
new failures. Include the shape in that menu too. For growing
chains use the [nonmutual cleanup](FORECAST_CHAIN.md#applying-the-mechanism)
on the enlarged set of offending pairs. The insertion tree,
priority shape and public reports identify those pairs. Outside
the hit mask none is mutual, so the free-matroid sweep still
needs zero passes. For fixed chains the shape and reported intervals
determine all failures, and outside the hit mask the source slot
is strictly outside each offending B. Use the extreme separating
tests of [the radius proof](FOREST_RADIUS.md#certify-the-remaining-failures).
No numerical masses are used in either search.

## Why this shrinks every measure

First give each site a nonnegative integer mass. Expand it
conceptually into that many consecutive tokens, numbered from one
globally. The scale of a token is the largest power of two dividing
its number. Give each site the maximum scale of its tokens, or zero
when empty. Use decreasing scales as priorities with public ties.

In any interval with positive mass there is a unique token of
maximum scale q. Between two odd multiples of q lies a multiple
of 2q. On either side of the maximum there are fewer than q
tokens in the interval, since the next multiple of q in either
direction would have larger scale. Removing the entire site only
shortens the remaining runs.

Suppose B has positive mass and avoids d levels. It follows one
branch through all d splits. Scales at least halve at each step.
The second scale is strictly below μ(A), since the first two
selected tokens are distinct multiples of the second scale and
lie in a run of μ(A) tokens. After the last split,

    μ(B) < last scale ≤ second scale / 2^(d−2) < μ(A)/K.

Zero mass in B is immediate. For arbitrary real masses choose
nonnegative rational masses preserving the sign of every difference
μ(A) − K μ(B) and each individual mass, including equalities.
There are only finitely many intervals. The equalities define a
rational linear subspace, with rational points dense in it by
Gaussian elimination, and all remaining conditions are open there.
Clear denominators and use the same priority order. This also
explains why no precision parameter enters the comparison count.

## Limits and checks

This gives no small common deletion set for all orders of priority.
A measure supported on one site can attack that site alone. Nor
does the argument force the residual matching itself to be small
when many later endpoints crowd each earlier bracket. The general
linear bound remains open.

[Lean](../../LinearMatroid/PriorityRadius.lean) checks the token spacing,
one-split side bounds, scale decay, the matching charge and non-strict multiplication on
walks. The tree encoding, tape composition and real-weight extension
are written proofs. Run `python3 -B scripts/check_priority_radius.py` for
875,000 local nodes over all six-site weights from zero to four,
plus an uneven example. It checks local root recovery and decay,
not the full comparison algorithm.
