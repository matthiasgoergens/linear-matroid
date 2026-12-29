# Can a basis save one bit over identifying the order?

[Lists of approximate answers](MENU_ROWS.md) extend the game to s = ⌊n/log₂(2n)⌋ mistakes, trading up to s comparisons for twice as many guesses per comparison.

Fix a positive integer L. On n labels give the solver the entire
unweighted matroid and a public table of K = 2^(Ln) distinct orders.
Hide a uniform row. The solver can compare any pair of labels.
Unweighted computation is free. Allow **Ln−1 comparisons** and ask for
the optimum basis. Put k = floor(n/log₂²(2n)). Even a mask within k
membership mistakes counts as a success.

**Dichotomy (written proof).**

* If exact Las Vegas optimisation takes expected O(n) comparisons on
  every input, for some fixed L every such table admits a deterministic
  strategy succeeding on at least 99% of rows, even with k set to zero.
* Otherwise for every fixed L there are arbitrarily large tables on
  which every strategy succeeds on at most 1/2 + o(1) of rows, even
  with the stated allowance for mistakes.

The first direction follows by truncating at Ln−1, applying Markov
and fixing the coins. Thus **any constant advantage over half**, for
one L on every sufficiently large table, settles expected linearity.
Conversely, for unbounded L even a fixed positive failure probability
forced on all strategies suffices to refute it. Half is the counting
bound for naming the row. We do not claim it is attainable.

## A stronger statement about the same hard tables

Use the [small projection construction](ROW_PROJECTIONS.md), so the
relative order on any t labels identifies the row for a suitable
t = o(n). Every comparison tree of mean cost O_L(n) on these tables
can have its leaves relabelled with row IDs so that **all but o(K)
of its successful rows** are identified. No new comparisons are needed.
In particular an always correct solver must reach a singleton leaf
with probability 1−o(1), even if it is allowed k mistakes on each row.
For depth d ≤ Ln the success bound is 2^d/K + o(1).

The earlier [cutoff](TABLE_CUTOFF.md) allowed polynomial lists of
indistinguishable rows at termination. It gave no useful success
bound one comparison short of Ln. The issue is real since for L > 1
many rows necessarily have identical answers. The point is that
very few such collisions can survive *along the search*.

## 1. Which answers are common inside a cell?

Recall precisely the input from the cutoff proof. Under failure of
linearity, for each L we have laws Q on orders for growing n, before
drawing the table. Inequality (6) there implies that any experiment
of mean cost O_L(n) under Q that sometimes certifies the whole answer
and otherwise abstains succeeds with probability o(1). Indeed take
q=n on success, q=0 otherwise, with no errors. This is uniform for
each fixed cost constant, and applies to strategies designed with Q.

A cell S is a conjunction of pair outcomes of positive Q probability.
Use Hamming distance on greedy membership masks. Under Q given S,
call a basis heavy if its closed ball of radius 2k has probability
at least n^(-50). Choose a maximal collection of heavy centres at
pairwise distances greater than 4k. Their balls are disjoint, so there
are at most n^50 centres. Every heavy basis is within 4k of one.

**After any comparison experiment costing O_L(n) in Q mean, the
probability that the answer is heavy in its terminal cell is o(1).**
To see this, use the cell's centres as a menu, abstaining if empty.
Apply [fractional probes](FRACTIONAL_PROBES.md) with exchange radius
4k and sample size ceil(n/log₂(2n)). This costs O(n). If the answer
is heavy a near centre survives and any survivor has O(n/log n)
membership errors, by the diameter bound and the triangle inequality.
Abstain if no centre survives. Run [exact repair](../repair/REPAIR_FRONTIER.md)
from any survivor with a fixed sufficiently large linear comparison
cap. On each heavy input its uncapped expected cost is O(n), so it
finishes with probability at least half. On all other inputs a
completed repair is still correct. The cutoff implication proves the
claim. This argument uses the matroid structure twice, to search
the menu and to validate the resulting prediction.

## 2. Light answers rarely pair up

Draw K independent rows from Q as in the projection construction.
Keep the simultaneous concentration conditions there. For every cell
with empirical count m ≥ n¹² its mass agrees with Q to relative
error O(n⁻³). Require also that its conditional fraction of heavy
answers agrees to additive O(n⁻³). This last test uses a fixed event
per cell defined from Q before sampling. Conditional on the indices
landing in S, their orders are independent with law Q given S.
The same bounded-variable tail and union bound over at most 3^(n²)
cells apply.

For **every** cell with n¹² ≤ m < n¹⁸ require additionally that there
are fewer than j = ceil(m/n) disjoint pairs of light rows at distance
at most 2k in answer. For a specified pair the conditional probability
is at most n^(-50), by exposing its first row. Specified disjoint
pairs are independent. The failure probability given the indices is
at most

    m^(2j) n^(-50j) ≤ n^(-14j).

This is negligible even after the same union bound since j ≥ n¹¹.
So we can fix a table passing all tests and the earlier separation
and projection conditions. The tests are simultaneous because the
solver sees the table before it chooses its questions.

## 3. Stop at the first small cell

Fix a deterministic tree of mean cost O_L(n) on the table. At each
branch stop on first reaching fewer than n¹⁸ rows, or at the tree's
own leaf if earlier. Give empty branches an immediate stop. The same
pruned experiment costs O_L(n) under Q since all internal nodes
have at least n¹⁸ rows and their masses agree to relative error o(1).
Thus by section 1 and concentration, the total table probability of
a heavy answer at a stopped node with at least n¹² rows is o(1).
Here we transfer heavy events only at disjoint terminal cells.

A jump to fewer than n¹² rows has conditional probability at most
2/n⁶ at any internal node. Summing against the node masses gives
O_L(n⁻⁵) probability of such a jump. Very unbalanced trees are allowed.
At a leaf that stopped with at least n¹⁸ rows, a single mask can
cover at most n^(-50) conditional Q mass of light answers, since
any one covered light answer is within 2k of all the others.
To transfer this bound require the same additive O(n⁻³) concentration
for light answers covered by each mask in each large cell. The extra
factor 2^n in the union bound is harmless. Thus these leaves also
account for o(K) successful rows.

At each remaining stop with m rows, keep only light rows. Look at
the original suffix tree below the stop. Pair off successful light
rows **within each final leaf**. Each pair has answer distance at
most 2k since the leaf gives one mask. All these pairs are disjoint,
so by section 2 they number less than ceil(m/n), hence at most m/n.
Discard both rows of each pair. At most one successful light row
per final leaf remains, at total additional loss at most 2K/n.
Name that row there. This proves the relabelling assertion.

For randomised bounded-depth strategies fix the coins. For a mean
bound one can also average directly. The heavy-event argument under
Q uses the randomised pruned tree, the jump estimate uses mean cost,
and the simultaneous bounds apply for every tape. Relabelling can
depend on the tape. No conclusion here gives a lower bound without
the initial hypothesis of failure of linearity.

[Lean](../../LinearMatroid/LastBit.lean) proves the suffix extraction
for arbitrary lists of rows, tests and report compatibility, and
the binary leaf bound. The concentration, menu argument, pruning
and asymptotic dichotomy are written proofs.
