# Spending the singleton savings only once

The [sliding sweep](SLIDING_SWEEP.md) weakens the test below by
using different nested ideals for different centres.

Suppose we have 100 groups of rows, one per suspect. Every row in a
group has that sole hit. We would like to keep 1,000 more rows whose
suspects come from the same pool. Their lists might even be identical.
The [one-centre argument](STAR_SWEEP.md) can charge one more error to
a group that saved its allowance. How do we stop a thousand errors
claiming the same saving?

Here is a sufficient test allowing **all** the extra rows at once.
The test is stronger than just asking that their hits lie in the pool.

## Algorithm

Use the [usual notation](TWO_SUSPECTS.md). For a row c of the
guessed basis, A(c) consists of cheaper outsiders that are possible
exchange partners under the public comparisons P. Its hits N(c) are
the members y of A(c) with c F y.

1. Identify all rows with exactly one hit by two batched minimum
   searches. Group them by sole hit a(x). Choose any collection of
   groups, with label set B. Require that for each chosen row x,
   the only y in B satisfying x F y is a(x).
2. Choose a disjoint set T of prospective extra rows, called centres.
   No chosen singleton row may precede a centre in F. Let U be the
   union of the centres and all their F successors.
3. Keep every centre c satisfying

       A(c) ∩ U ⊆ B.

   Test this with one batched minimum search. For each c request
   the cheapest public possible outsider partner in U outside B,
   if any, and compare it with c.

All choices in steps 1 and 2 can use the transcript so far. The
third batch is for one chosen configuration. It does not evaluate
exponentially many alternative configurations for free. One may
also shrink T after the test, since U can then only shrink.

**Guarantee.** Among all chosen singleton rows and retained centres
together, at most |B| predictions are wrong. Three batches suffice,
so this takes expected O(n) weight comparisons. There is no
disjointness condition on the centres' lists, or size limit on them.
A centre must check even partners following *another* centre in F.
This extra check is the cost of the shared proof.

## The common order

Let S be just the erroneous chosen singleton rows. They have distinct
hits by [uniqueness](SELF_WITNESS.md). For each row c write Q_c for
the strict true prefix. Define two F ideals

    J = complement of the union of the cones ↑x for x in S,
    K = complement of U,

where ↑x includes x. Every centre lies in J and outside K.

**Preservation lemma.** If a retained centre c loses in the true
order, then it is spanned by

    J ∩ (K ∪ Q_c).

In fact the lemma needs only that every y in A(c) outside both
J and K belongs to a(S). Here y belongs to B by the test and follows
some x in S, so y = a(x).

To prove the lemma, use the [cutoff induction](STAR_SWEEP.md#why-sweep-the-true-order)
with this K in place of O_c. Start by assuming the displayed prefix
does not span c. This is exactly the base case of the induction.
At a first failure, projection again puts the trigger y outside
Jₙ ∪ K, hence outside J ∪ K. It is in Q_c since every added label
is in K. It is a possible outsider partner, so the weaker hypothesis
already gives y = a(z) for some z in S. The same two singleton
bounds give the contradiction. One detail matters here. We no
longer know c F y. But c precedes y in the chosen scan order by
the trigger lemma, so c still belongs to O_y, which is all the
independence argument needs.

Now stably partition the true order q into three blocks

    J ∩ K,    J − K,    everything outside J.

This order r respects P because J ∩ K and J are ideals. The prefix
of **every** centre c is exactly J ∩ (K ∪ Q_c). Thus all the centre
errors survive in one order. No comparisons are spent constructing
it. Neither S nor r needs to be known by the algorithm.

In the guessed order put K first, keeping an F extension. Apply the
[distinct trigger lemma](../exchanges/EXCHANGE_SATURATION.md#two-legal-squares)
with this guess and r. A centre's trigger follows it in the guess,
hence lies outside K. It belongs to its r prefix, hence to J and
Q_c. It is therefore in A(c) ∩ U and so in B. Since J excludes
a(S), these distinct triggers belong to B − a(S). This proves the
count, even if the centres all have the same list.

## What this gives for matching

The assigned partner y is cheaper and possible, but c F y need
not follow from the proof. If every member of A(c) ∩ U also
follows c in F, the assignment does give an injection into genuine
hits. This holds, for example, when all centres have the same
outsider successors.

The preservation step has an additional use. Every hit for a centre
under r is an original hit lying in J, because F successors of c lie
outside K. Thus one can instead apply any applicable hit theorem to
the remaining centres under r. For example, if at most two labels
of B are unused by singleton errors, [two columns](TWO_SUSPECTS.md)
suffices for the count assuming only N(c) ⊆ B and the weaker
preservation hypothesis above. That condition on the number of
unused labels involves the unknown errors, so this last observation
is structural.

[Lean](../../LinearMatroid/StarSweep.lean) proves the preservation lemma
as `TwoSuspects.preserveLoss` and the simultaneous assignment as
`TwoSuspects.sharedSweep`. The public test and comparison accounting
are written corollaries. We still lack a way to obtain a positive
linear [repair score](NOISY.md) on every two-basis instance.
