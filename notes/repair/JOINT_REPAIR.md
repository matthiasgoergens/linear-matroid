# Correct a whole batch for the price of the distinct keys

[Releasing a small core](CORE_REPAIR.md) improves repeated-key
count repair to O(n + k H log₂²(2H) (1 + log₂ b)) expected
comparisons, where k is the total absolute count error,
H = 1 + log* n and b = ⌈log₂(2 + log₂(n+1))⌉. New outside winners
are charged once along a path of samples.

[Count repair](COUNT_REPAIR.md) now handles arbitrary repeated keys
and charges net errors in predicted win counts across the whole family.

On n labels with one hidden strict weight order, take any fixed
family of matroids on subsets. For each row i give **any** predicted
subset Bᵢ of its ground. Let Gᵢ be its true minimum basis and put

    k = Σᵢ |Bᵢ △ Gᵢ|,       b = log₂(2 + log₂(n+1)).

**Theorem.** All answers can be recovered exactly in expected

    O(n + k b (1 + log₂ b))

comparisons on each order, with no knowledge of k. The same label
can be used in any number of rows, in either role. The errors are
counted with multiplicity. Unweighted computation is free.

This is the [single-prediction bound](REPAIR_FRONTIER.md) with
the **same overhead paid once for the entire family**. Taking all
predictions empty improves the [total rank bound](../batches/GROUP_REPORT.md)
from a squared double logarithm in the worst rank to a double times
a triple logarithm in n. Full predictions charge corank instead,
independently per row. Keep the [squared error](../batches/BATCH_CORRECTION.md)
and individual scale bounds when smaller.

## Synchronise the square

Use [the shared square](SQUARE_REPAIR.md#four-corners) simultaneously
on all rows. A node has N distinct keys. Draw **one** independent
rate-p bit per key. Inside each row sample both the proposed winners
and the remaining labels using these same bits. Within that row the
two samples are independent because their grounds are disjoint.
Dependence across rows is unrestricted.

There are three recursive batches in order.

1. Solve all sampled corners, contracting unsampled predicted winners
   and deleting unsampled predicted losers.
2. Filter both outgoing directions. Put the two middle corners of
   every row into **one batch**, after fixing certified labels.
   They do not need each other's answers.
3. Filter both remaining directions into the final corner. Solve
   the final live problems together and lift.

At every corner restrict the old prediction to its live labels.
In a restore step an outsider loses if spanned by the cheaper source
winners. Source row losers remain losers. A release step uses the
same rule in the reversed dual, taking complements inside each row.
These are the exact fixings of the square. In particular the two
incoming sets of conclusions at the last corner are compatible.

For each arrow pool all the filter calls. Unspanned keys are
automatic survivors. For the remaining tested keys use the source
basis's fundamental supports in the target. A key survives just
when the maximum of its support plus itself differs from the key.
Empty supports cause no problem. [Sparse maxima](../batches/SPARSE_MAXIMA.md)
with these keys as guesses therefore costs expected O(N+v) if v
occurrences survive the arrow. Each arrow is one polarity, using
the reversed order when needed. Even if the same key is a centre
in many rows the number of erroneous guesses is at most v.

## Count keys at each stage and errors in each row

Write S for the common sample and V for the total number of
survivor occurrences over the four arrows, including surviving
sampled candidates. Let M be the sum of the three child ground
sizes, counting distinct labels within a batch. Then

    M ≤ 2|S| + V,      E V ≤ 2k/p,      Σ child errors ≤ 2k.

The first batch lies inside S. The union of the two middle corners
lies inside S plus the first two survivor lists. Each label of a
final corner must survive its corresponding incoming filter.
Counting the two middle batches separately could charge a sampled
label twice there when its roles differ across rows.

The other two inequalities follow row by row from
[square cancellation](SQUARE_REPAIR.md#where-the-error-goes).
For a row with a missed winners and c false winners, either vertical
arrow has expected survivor count at most a/p, since sampled
survivors are precisely sampled outsider winners and survival ignores
the label's own bit. Either horizontal arrow has bound c/p by
duality. Errors over the four corners total at most 2(a+c) on
each draw. No estimate conditions on an already observed corner
answer. All child inputs are defined by exact mathematical answers,
and use fresh internal coins.

## Terminal cost and recurrence

Fix an integer L = Θ(b), L ≥ 2, at the root. In constant units a
terminal batch on N keys with k errors costs at most L N/2 + L k
in expectation by [the joint forest code](../batches/JOINT_FOREST.md).
Indeed N log₂(1+k/N) = O(k). Scale units so all four filters
together cost at most N + E V. Empty batches cost zero.

Let Dⱼ = 2^(2^j) and take h least with Dₕ ≥ L. At height j+1 set
D = Dⱼ and p = 1/(4D). Then E M ≤ N/(2D) + 8Dk. If the height-j
bound is (2 + L/D)N + cⱼ L k, the next bound is at most

    N + 8Dk + (2 + L/D)(N/(2D) + 8Dk) + 2 cⱼ L k
      ≤ (2 + L/D²)N + (2 cⱼ + 32) L k.

Here D ≤ L. Starting at c₀ = 1 gives cₕ ≤ 33·2^h and
2^h = O(1 + log₂ L), proving the theorem.

[Lean](../../LinearMatroid/JointRepair.lean) checks the key charge and
recurrence by reduction to the [single-row estimate](../../LinearMatroid/RepairFrontier.lean).
[Tests](../../scripts/check_joint_repair.py) enumerate every common sample
on tiny overlapping batches, weighting each tape exactly for p=1/8.
They use rank tests in place of sparse maxima. The joint algorithm
and probabilistic analysis are written proofs.
