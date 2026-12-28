# How much can two greedy answers disagree?

[Splitting at a rank cost](RANK_SPLIT.md) extends the strong component
argument to recursive cuts. A complete bipartite set of backward
exchanges can cost one unit, independent of its vertex cover.

[Strong components after deletion](SEED_COMPONENTS.md) share a rank
budget of k after k exceptions. Matching loss is linear for bounded
component size and for simple directed cycles of arbitrary length.

Suppose we have already compared some weights. Let P contain the known
strict comparisons, directed from cheaper to dearer. Two matroids M,N
on the same n labels will be optimised in the **same** unknown order
extending P. An auxiliary problem on fewer labels can use loops on
the rest.

We can compute the worst disagreement by finding a smallest set of
labels from which the following process reaches everything. Start with
nothing processed. A label is ready once all its P predecessors have
been processed. Process a ready label x if any of these conditions holds.

* We chose x as a seed.
* M spans x from the processed labels.
* N spans x from the processed labels.

Use any permitted move, or take all available moves in parallel. Seeds
also have to wait for their comparisons. Let τ be the minimum number of
seeds that suffice. Write G and H for the two greedy answers.

**Theorem.** Over orders extending P,

    min |G ∩ H| = τ,
    max |H − G| = rank(N) − τ,
    max |G △ H| = rank(M) + rank(N) − 2τ.

The same order attains all three extrema. More precisely, a seed set S
suffices exactly when some extension has G ∩ H contained in S. Thus
minimum nonnegative cost of a sufficient seed set gives the minimum
cost of shared winners. This concerns two matroids on one order.
[Two orders on one matroid](../cuts/PAIR_OVERLAP.md) pose a different problem.

## Why it works

Follow any extension, using its shared winners as seeds. Every other
label is spanned in at least one matroid by the labels before it, so
the entire order can be processed. Conversely, a complete processing
sequence respects P and each nonseed loses in at least one scan.
Processing more labels can only make a move easier, by diminishing
returns. Thus even an arbitrary legal first move can be completed
whenever a solution exists.

With no comparisons we may start with the seeds, then alternate
taking the two closures until neither changes. In particular τ is the
smallest size of a set contained in no proper common flat. This gives
a closure description of the [variation distance](../adaptive-tests/PROJECTED_VARIATION.md)
even when the matroids have different ranks.

For example on four labels let M have parallel classes 12 and 34,
and N have parallel classes 13 and 24, each of rank one. Seed 1
unlocks 2 and 3, then 4. The order 1,2,3,4 gives answers {1,3}
and {1,2}. If both 1 and 4 must precede both 2 and 3, the minimum
rises to two. Now 1 and 4 necessarily win together in both scans.

## A hitting set formulation

For any proper subset D consider the nonempty set F(D) of remaining
labels whose predecessors all lie in D. Keep F(D) as a constraint
only if **every** member increases rank over D in both matroids.

A seed set suffices exactly when it hits all these constraints. Indeed
in any extension the first label outside D is in F(D) and wins in
both scans by diminishing returns. Conversely, if processing stops
early, the processed set D gives a missed constraint. It suffices to
use downward closed D for the converse, though the forward argument
works for arbitrary D.

For transitive P one can equivalently enumerate antichains F. Use
D equal to the complement of the upward closure of F, and check the
two rank increments for every x in F. These are exactly the constraints
from downward closed D. With P empty and N free the minimal constraints
are the cocircuits of M. With arbitrary P and N free, the minimum
hitting sets are precisely the possible greedy bases of M. Indeed
their size must be rank(M) and each contains a possible basis.

This also gives lower-bound certificates. Give the constraints
nonnegative weights with total load at most one at each label. Then
the total weight is a lower bound on τ, since every sufficient set
must hit every constraint. No integrality of this relaxation is needed.

## Testing predictions without any new weight comparisons

For a fixed proposal B take N to have B as its unique basis, with
all other labels loops. Then τ counts the minimum number of correct
members of B. To decide if **more than k** of its labels can be wrong,
try every (k+1)-subset T of B and run the process with S = B − T.
Success for any T exhibits a single order making all of T lose.
If |B| ≤ k the answer is immediate. The test uses at most

    binomial(|B|, k+1)

closure runs, each polynomial in n given a rank oracle. For a general
auxiliary N one can enumerate all subsets of the ground set of size
rank(N) − k − 1 instead. A failed run gives a new hitting constraint,
so exhaustive enumeration is optional. This work can be expensive
in machine time. All of it is free in the weight comparison model.

For the [noisy auxiliary reduction](../sampling/NOISY_CORE.md) let N have rank
w on U and corank h there. The worst score on a transcript is exactly

    w − h − 12(w − τ).

Thus it suffices, for instance, to learn transcripts with a packing
of constraints of total weight p making w − h − 12(w − p) large
enough in expectation under the hypotheses of that reduction.
This provides a sufficient certificate for a transcript, without
assuming that a good worst-case score is necessary for a randomised
strategy. The [fixed prediction reduction](../repair/PREDICT.md) uses the same
test with a unique auxiliary basis.

## Lean

[JointSeeds.lean](../../LinearMatroid/JointSeeds.lean) proves the
set-containment equivalence (`exactTest`), extension from arbitrary
permitted partial scans (`complete`), the equivalence for every
monotone natural-valued budget (`budget`), and success after n
parallel rounds (`parallel`). The proof uses the two rank functions
and the precedence relation directly. No transitivity is needed in
these theorems. The algorithmic applications and the antichain
description above are written consequences.
