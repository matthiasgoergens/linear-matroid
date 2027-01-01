# Bounded runs give linear comparisons

[Local comparison batches](RUN_BATCH.md) give O(n log₂(2+log* n)) for bounded average runs, and linear comparisons for linear total edits on a fixed-depth tree.

Suppose independence in a known matroid is given by upper quotas on
subsets. Order these rows in any public way. For label x let dₓ be
the number of runs of consecutive rows containing x. Put d = max dₓ.
Neither weights nor the unknown answer enter this definition.

**Theorem.** Exact minimum basis selection takes expected

    O(n (1+d) log₂(2+2d))

weight comparisons on every order. In particular it is linear for
any fixed run bound. More generally for any fixed p > 1 put

    D = (Σₓ (1+dₓ)^p / n)^(1/p).

The expected bound is O_p(n D log₂(2D)). This includes unbounded
individual run counts. The same conclusions hold for a presentation
of the dual, using reversed order and complementation. Use public
tie breaking. Unweighted searches, including finding presentations
and row orders, are free. The quotas need only describe independent
sets of labels. No assumption about their fractional relaxation is
needed. Arbitrary interval quotas need not define a matroid.

The [interval method](INTERVAL_PRICES.md) paid for repeated local
solves at the ends of runs. We can avoid those solves altogether.
The key is a structural obstruction to deep [packings](../cuts/PACKING_DEPTH.md#the-obstruction).
The proof uses all the rows, even ones never tight at the optimum.

## Private rows and shared rows

A minor inherits a presentation with the very same row indices.
Fix a basis of the contracted set, subtract its occupancy from each
quota and intersect the rows with the remaining labels. An independent
set of the minor is precisely one extending that fixed basis to an
independent set. Surviving columns have the original membership bits.

In any such presentation, each circuit Q violates a row. By minimality
that row contains Q and has capacity |Q|−1. Indeed omitting any one
element of Q must remove the violation. Two consequences follow.

* In a connected matroid of size at least two, each pair of distinct
  labels shares some row. Use a circuit through both.
* In a direct sum of connected matroids of size at least two, the
  rows meeting just one summand suffice to present that summand.
  A row violated by a circuit of this summand cannot contain a label
  of another summand. Otherwise remove one circuit member and add
  the external label. This independent set still violates the row.
  All dependent sets contain a circuit, proving sufficiency.

Call the second kind of row private to its summand. Privacy is tested
on the surviving labels of the direct sum. A row can contain other
labels in the parent. Connectivity does **not** require one common
row for the entire matroid. For example the rank-two uniform matroid
on four labels can use all triples with capacity two.

## The interval count

Let a connected parent have a direct-sum minor with t connected
summands of size at least two. In each summand choose one representative
whose column needs at least j runs on its private subsequence.
Assume j ≥ 1 and every representative has at most j runs in the
parent. Then

    t − 1 ≤ 2j.                                                 (1)

Deleting positions from a binary string cannot increase the number of
runs of ones. In particular each of the j parent runs must hit a
private row, or at most j−1 intervals would suffice on the subsequence.

Fix one central representative. For every other representative choose
a shared row in the parent, using connectivity. It lies in one central
run and one run of the neighbour. Choose a private row in that
neighbour's run. It lies strictly left or right of the central run,
since it omits the central representative. Charge the neighbour to
the central run and this side.

Two neighbours cannot use the same slot. For example if both private
rows are on the left, the run from the farther private row to its
shared position includes the nearer private row. This contradicts
privacy. The right side is symmetric. There are 2j slots.

A useful stronger observation is that **at most 2j+1** summands
can even have a representative needing j private runs when all parent
columns have at most j runs. Apply the same argument to just those
representatives. There is no need for the summands to be isomorphic.

## Packing depth

Use the default levels of [packing depth](../cuts/PACKING_DEPTH.md#the-obstruction).
We need only two facts about their definition.

1. Level zero consists of connected matroids on at least 2048 labels.
2. A level-j matroid for j ≥ 1 is connected and has a direct-sum
   minor of t level-(j−1) members with Σᵢ 2^(−|Nᵢ|) > 1. Take no
   removals and the one-block partition in the level test. The size
   bound |Nᵢ| ≥ 2048·2^(j−1) implies t > 2j+1.

Inductively **every** presentation of a level-j member in **every**
row order has a column with at least j+1 runs. The base follows
from a circuit. For the step use the private presentations of the
summands with the row order induced from the parent. Induction
gives j private runs somewhere in each. If all parent columns had
at most j runs, (1) would contradict the number of summands.

Consequently no minor of the input is at level d. The packing depth
h, the first excluded level, is at most d. This is also true for the
dual by dual invariance of the levels, without transferring the rows
to a dual presentation. The [packed future theorem](../general/PACKED_FUTURE.md)
now gives the asserted maximum-run bound. Its deterministic prediction
bound is O(n (1+d) log₂(2+2d)) as well. A fixed d also suffices using
the older O(n (1+h)²) theorem.

## An average with a little extra integrability

The maximum over all minors is too pessimistic for D. Instead let
a = 1/p < 1 and use [square repair](../repair/SQUARE_REPAIR.md#fresh-predictions-allow-more-errors).
Fix a small constant sampling rate s ≤ 1/4 depending only on p and
put ε = s²/2. At a call on v > 0 labels delete temporarily all
labels satisfying

    1 + dₓ > D (n/(εv))^a.

There are at most εv such labels by the original sum of powers.
Solve the restriction exactly by the maximum-run theorem. Predict
its answer on the surviving labels and zero elsewhere. All actual
winners still present win in the restriction by diminishing returns.
Its rank is at most the original call's rank. Thus each deleted
winner accounts for at most one additional mistake, and the mask
has at most 2εv wrong bits. No knowledge of which labels win is used.

With both square rates s the expected total size of the at most
four children is at most

    [2s + (2/s−2)·2ε]v ≤ 4sv.

All children are minors and the original dₓ remain upper bounds.
Including the restriction solve, the expected cost at this call is

    O_s(v D (n/v)^a log₂(2D(n/v)^a)).

Choose b = (1+a)/2 < 1. Since log₂ z = O_p(z^(b−a)) for z ≥ 1,
the cost is O_{s,p}(D log₂(2D) n^b v^(1−b)). At depth i there are
at most 4^i calls with expected total size at most (4s)^i n.
Pad by zeros and apply concavity to the sizes and then to their sum.
The expected cost at that depth is bounded by

    O_{s,p}(n D log₂(2D)) · [4^b (4s)^(1−b)]^i.

Take s so small that the bracket is below one. The tree terminates
almost surely by geometric expected volume. This proves the second
bound. More generally the argument works for any minor-monotone
per-label costs with the same maximum-cost solver.

## Scope and proof status

[Lean](../../LinearMatroid/RunPacking.lean) proves that every interval
in a minimal private cover is needed, the two-neighbour exclusion,
and the injection giving (1) from the shared and private positions.
It also checks the private quota arithmetic and the abstract level
induction conditional on the slot count for the private presentations.
The matroid reduction and moment estimate are written proofs. The underlying packed future algorithm also has
[partial formalisation](../../LinearMatroid/PackedFuture.lean).

This settles the fixed-run question without bounding the number
of rows. It does not imply linear comparisons when only Σ dₓ = O(n).
At p = 1 the power of the live size in the repair estimate disappears.
Nor is there a universal bounded-run presentation. The [deep laminar
examples](../cuts/PACKING_LAMINAR.md) force arbitrarily many runs
in every presentation, even though their own selection algorithm
is linear. A more general result would need to accommodate those
branching presentations or use other structure.
