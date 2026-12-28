# How large should release batches be?

Use the [random release model](RELEASE.md) starting from a basis.
Only the optimum at the end of each batch is requested. All labels
eventually become free. Let b_i be the positive batch sizes summing to n.
Count only comparisons, with offline access to the schedule.

**For laminar matroids the following bounds are tight** in worst-case
expected comparisons with an independently uniform release permutation.
The lower bounds already hold for pairs under one root quota. The
upper bounds work for every release permutation.

| Batch after x releases (round up, clip at the end) | Comparisons |
|---|---|
| One label | Θ(n log n) |
| x/log n or x/log(2+x) | Θ(n log log n) |
| Any fixed positive fraction of x | Θ(n) |

Start with one label. These are asymptotic statements for the specified
growth rates. An upper bound on batch size alone only supplies the
lower-bound direction. Logs below are binary.

## Lower bound from the largest batch

Write b = max b_i. Return to the pair construction with n = 4m.
At the auxiliary half-time checkpoint, with constant probability at
least m/64 available intermediate labels are selected. This statement
is about the optimum, whether queried or not. Advance to the first
batch boundary at or after that time. Each elementary release can lose
at most one of these labels, so at least m/64 − b remain selected.
For b ≤ m/128 this gives a set of q ≥ m/128 available intermediate
labels identifiable from the answer and the fixed release information.
Take all the available intermediate winners at that boundary.

All q stay available, and none wins at the end. Their last selected
**batch boundaries** order them from dearer to cheaper, now with ties.
Indeed a cheaper member must still be selected whenever a dearer one
is. Any group sharing a last boundary must disappear during the next
batch. Since one release loses at most one, every tie group has size
at most b. Re-entry causes no problem.

Fix all randomness except the uniform permutation of the m intermediate
weights, as in the single-release argument. The event above and q depend
on counts, independently of that permutation. A leaf fixes the q labels
and their ordered groups of sizes g_j. Its probability is at most

    (∏ g_j!) / q! ≤ b^q / q!.

Thus conditional expected depth is at least q log(q/(e b)), using
q! ≥ (q/e)^q. This gives Ω(n log(n/b)) when b = o(n). For all batch
sizes the final answer alone has a worst-case Ω(n) bound on this family,
for example by fixing the m winning pairs and independently choosing
which member is cheaper. Together the bounds give Ω(n(1+log(n/b))).
The order must be uniform independently of the weight-oblivious initial
basis and weights. The tie argument only needs a cap on the batch sizes.

## Upper bound from the whole schedule

Assume each minor admits a static solver using O(s) comparisons on s
labels with a uniform constant. The total offline comparison cost is

    O(n + ∑ b_i log(n/b_i)).

In particular the overhead per label is bounded by a constant plus
the entropy of the batch containing a uniform random label. The proof
also bounds static solver input volume without any linearity assumption.

### Compress one interval

For an interval containing v releases, contract or delete all later
labels according to their starting status. Earlier releases are free.
There may also be inherited decisions from the parent interval. In the
resulting minor write P for remaining old free labels and V for the v
labels released within the interval.

Compute two static optima on P, first deleting V, then contracting V.
Call them U and F respectively. For every requested time in the interval,
the selected old labels contain F and are contained in U. Indeed at an
old label the conditioning set in greedy consists of cheaper old labels,
the still frozen winners in V and cheaper free labels in V. It lies
between the two endpoint conditioning sets. Diminishing returns applies
even when contracting all V is only a hypothetical rank test.

Contract F and delete P − U throughout this interval. Every target
optimum respects these decisions, so the remaining problem lifts exactly.
In particular jointly contracting fixed winners and still frozen winners
is safe. By the [cut identity](../boundaries/BOUNDARY.md),

    |U − F| = rank(P) + rank(V) − rank(P ∪ V) ≤ v.

Keep those old labels unordered. With V, at most 2v labels remain.

### Split by release volume

At a nonleaf interval choose the first batch crossing or reaching half
the interval's volume. Recurse separately on the batches before it,
the single middle batch and the batches after it, omitting empty parts.
Pass the compressed minor to each child, fixing later releases and
turning earlier ones into old free labels. A single-batch leaf needs
only one direct solve after releasing that batch.

The root has n labels. Each internal node of volume v passes at most
2v labels to each of at most three children. Each child pays for at
most two static calls on its input. The total input volume is therefore
at most 2n plus 12 times the sum of internal node volumes. Charge each
internal volume once to its constituent labels. Each non-middle descent
halves volume or better, and the middle child is a leaf. A label in
batch i is charged at most 1 + log(n/b_i) times. This proves the bound.

### Applying the bound

For growth x/L with L ≥ 1, a nonfinal batch containing release number
t has size at least t/(L+1), since x ≤ L b_i and t ≤ x+b_i.
The entropy sum for those batches is at most

    n log(L+1) + ∑_{t=1}^n log(n/t) = O(n(1+log(L+1))).

One clipped final batch contributes O(n). This also covers x/log(2+x)
by taking L = log(2+n). Both logarithmic schedules have maximum batch
O(n/log n), proving matching bounds. For a fixed 1% growth factor the
same proof takes L = 100. Even independent recomputation suffices then,
since the checkpoint sizes sum to O(n), but the entropy estimate gives
logarithmic dependence on L instead of linear dependence.

## Scope

The class of laminar matroids has a linear static solver and is closed
under minors (contract an independent set by subtracting its counts
from capacities, and contract a dependent set via a basis and deletion).
For general matroids even the final static call is an open problem.
The lower bound concerns producing all requested answers. It does not
apply to an algorithm using a random release internally and keeping
only certificates, or to [coordinated release permutations](RELEASE.md).

[ReleaseBatch.lean](../../LinearMatroid/ReleaseBatch.lean) checks the interval
sandwich and size inequality, weak ordering of last times and a loss
witness for each disappearing label. The schedule analysis and entropy
proof are written arguments. [scripts/check_release_batch.py](../../scripts/check_release_batch.py)
implements the recursion and checks random binary instances using a
sorting oracle for static solves. It tests input volume and correctness,
without claiming that sorting gives a linear static solver.

[A branching version](RELEASE_TREE.md) asks for a frozen-minor answer
at every tree node and gives a linear expected bound for random grouping
of bounded-size branches under one root.
