# Reduction to two bases with nearly equal prefix ranks

[The flat winner game](../prediction/FLAT_GAME.md) combines this promise with strict balance and arbitrarily small positive expected payoff.

[Random pair votes](../rivals/PAIR_VOTE.md) measure the area under the
prefix-rank excess. Projection converts any weak vote into a
random feasible basis. Greedy completion can slip below half.

[Shared padding](../structure/SHARED_PADDING.md) transfers prediction accuracy with
arbitrarily small loss even when almost every half is a basis.

[Critical density](../prediction/CRITICAL_DENSITY.md) gives a uniformly dense
hard sequence if linear optimisation fails. Even an auxiliary problem
whose winners almost all lift cannot gain a linear rank excess.

Fix **any** constant ε > 0. Use increasing, tie-broken weight order.
Suppose we are given two disjoint bases A and B partitioning the N labels,
and promised that **every cheap prefix P** satisfies

    0 ≤ 2r(P) − |P| ≤ εN.                                    (1)

The lower bound is automatic since the two colour classes are independent.
The upper bound concerns the actual hidden order. The solver does not get
the prefixes as input.

**Theorem.** It suffices to solve this promised problem in expected
linear comparisons to obtain the same bound for arbitrary matroids on
arbitrary orders. Even the [noisy partial prediction](../certificates/NOISY.md) guarantee
on these promised inputs suffices. Constants may depend on ε.
The reduction is deterministic. With exact answers and deterministic
linear comparison cost on the promised problem it gives deterministic
linear comparisons in general.

## Finding a large piece

Start on the [ordinary two-basis problem](../projections/PARTIAL_STEP.md) of size n.
We only seek winners. The point of following a single child is that
we can afford to lose a constant fraction of the labels each time,
provided the number of steps is bounded.

Choose a fixed even D ≥ 8 with 6/D ≤ ε. Maintain a current matroid on
m labels and an integer j, initially D/2, with

    D r(X) ≥ j |X|    for every subset X.                      (2)

The ranks and order below are those of the current problem. If m < D²,
solve directly by sorting. Otherwise partition in weight order into
buckets of size D floor(m/D²), except possibly the last, which may be
shorter. The internal orders are unnecessary. There are at most 2D+1
buckets, each of size at most m/D. This costs O_D(m) comparisons by
repeated linear selection. Check the rank at every bucket boundary,
including the end.

If some boundary prefix L satisfies

    D r(L) > j |L| + 2m,

restrict to L. Choose C ⊆ L maximising (j+1)|C| − D r(C), using only
unweighted information. Contract C and increase j by one. Comparing C
with C ∪ X proves (2) in the new matroid. Comparing C with the empty
set gives D r(C) ≤ (j+1)|C|. Hence the new size u satisfies

    D u ≥ D(r(L) − r(C)) > j u + 2m − |C| ≥ m.

Also j < D before the step. Every new winner was a winner before the
step. Restriction to a cheap prefix keeps all cheaper competitors,
and contracting C adds constraints to the greedy rank test. We make
no commitment to include C in the final answer.

There are at most D/2 such steps. We keep at least n / D^(D/2) labels
and use O_D(n) comparisons. At a direct solve, (2) gives at least m/2
winners. Otherwise every checkpoint now satisfies

    D r(L) ≤ j |L| + 2m.                                     (3)

## Return to exactly two bases without upsetting the order

Write ρ = j/D and R = r(E) in the remaining instance. We will keep
every label once and duplicate some of them in parallel. We want two
bases of size R. In addition we need at least 2ρ|U| occurrences from
every full bucket U. Merely adding arbitrary copies at the end could
destroy (1).

Temporarily have two copies of every label. Partition these copies
into three independent sets for the following three matroids.

* Red and blue each use the original matroid with parallel copies.
* The unused colour allows at most one copy per label and at most
  ceil(2(1−ρ)|U|) copies in each bucket U, including the final one.

The last matroid is a direct sum of truncated partition matroids.
For any subset of copies supported on X distinct labels, red and blue
each give rank r(X). The unused rank in U is the smaller of |X ∩ U|
and the bucket allowance, hence at least 2(1−ρ)|X ∩ U| since ρ ≥ 1/2.
The sum of the three ranks is therefore at least

    2r(X) + 2(1−ρ)|X| ≥ 2|X|,

enough for all the copies in the subset. The matroid partition criterion
gives the colouring. For completeness, the criterion follows by induction.
If a proper nonempty subset meets the sum of ranks with equality, partition
it first. Each colour there is a basis of its restriction. Contract this
subset in each matroid and partition the remainder, whose inequalities
follow by subtraction. Otherwise assign one label to a colour where it
is a nonloop, contract it there and delete it elsewhere. Each nonempty
remaining subset had at least one unit of slack and loses at most one.
The empty and singleton cases are immediate.

Extend red and blue separately to bases. If a colour needs a new label,
one of its two copies is available outside the other colour. Move it out
of the unused set. The allowance per label guarantees at least one
retained copy from the start. In each full bucket the allowance is an
integer without rounding because the size is divisible by D. Thus at
least 2ρ|U| copies are retained there. All choices can be found by
exhaustive search at zero weight cost.

Designate one retained copy per label as original and put any second
copy immediately after it. A comparison on different labels costs one
original comparison, and a within-pair comparison costs none. Parallel
copies after their originals never win. The new size N = 2R is between
m and 2m.

Take any prefix of length k in this expanded order. Let L consist of
the full buckets completed before its current bucket, using the last
bucket as current at the end. Then k ≥ 2ρ|L|. Its rank is at most
r(L) + m/D, even if the prefix splits a pair. By (3),

    2r(prefix) − k ≤ 2r(L) + 2m/D − 2ρ|L| ≤ 6m/D ≤ εN.

This proves the promise. Dropping predictions of second copies can
only improve the noisy score since each is wrong. Every correct real
prediction lifts through the entire path. The final rank is a fixed
positive fraction of the starting size, as required by either reduction.

## How closely must the bases agree?

Write η for the maximum in (1). At any prefix with a red and b blue
labels, the two deficits r(P)−a and r(P)−b are nonnegative and sum
to at most η. In particular |a−b| ≤ η. If Aᵢ and Bᵢ are the first i
labels of each colour, stop when both have reached i. One count is
exactly i, so

    i ≤ r(Aᵢ ∪ Bᵢ) ≤ i + η.

Thus after contracting either i-prefix, the other has remaining rank
at most η. The statements hold for **any** partition into two bases.
In the reversed dual the excess at a complementary prefix is identical
by the dual rank formula.

At η = 1 every even prefix is tight by parity. Each consecutive pair
then consists of one label per colour and the first i pairs have rank
i. The [unique matching argument](../projections/MATCHED_CUT.md) recovers the pairs
without knowing their order, so one comparison per pair solves the
problem. This need not hold at η = 2. For example, a direct sum of
copies of U(2,4) ordered by summand has η = 2 and multiple matchings.

The promise with fixed ε still permits unbounded η. Nor can one
infer that every small interval is easy. A direct sum of sufficiently
many equally sized two-basis problems ordered by summand satisfies
(1) even with arbitrary orders inside the summands. The reduction
locates a large piece of the original problem with the promise. It
does not yet solve that piece.

[FlatPrefix.lean](../../LinearMatroid/FlatPrefix.lean) checks winner lifting,
the density jump, size retention, the packing inequality and propagation
from checkpoints to all prefixes. Bucket selection, matroid partition
and the algorithmic composition are written proofs.

[Simultaneous prefix repair](../repair/PREFIX_REPAIR.md) now solves **all** cases
with bounded η in expected linear comparisons, and even the case where
the sum of prefix excesses is O(N). The εN promise still permits more.
