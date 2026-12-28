# A one-sided Borůvka step suffices on two disjoint bases

## What a soft heap buys

Use the survivor matroid of [shy heaps](../heaps/HEAPS.md), of rank r on n labels.
Write B for the optimal survivors and R for the union of reported batches.
If R covers the true deletions with e extra labels, then

    C = E − R ⊆ B,       |C| = r − e.

Contract C. The residual **rank is exactly e**, while corank stays n−r.
The reversed dual pass similarly bounds residual corank by its own excess.
Using both passes on the original problem leaves rank and corank equal
to the respective excesses, since the certified sets are disjoint.
These statements use only final report sets. An early report that
eventually becomes a true deletion costs nothing in e.

For example, with rank q on 2q labels and error 1/4, just one pass
contracts at least half the rank. The following reduction isolates
how little of this guarantee we would need for arbitrary matroids.

## The target

Fix an integer k ≥ 1. Suppose that on any matroid supplied as the
disjoint union of two bases of size q, a procedure returns at least
q/k labels belonging to the minimum basis using at most c·2q comparisons.
Use a strict order throughout. It need never report a loser.

**Then every matroid admits exact optimisation in at most 2kcn
comparisons.** The converse holds trivially by returning the optimum.
This concerns the comparison model with free unweighted computation.
The subroutine may be asked about duals and parallel extensions.

The [earlier reduction](../../THEORY.md#two-deterministic-reductions) solves
a dense restriction exactly before proceeding. A partial answer would
leave some of its optimum labels unknown. Instead we choose just one of two independent
calls, each of which gives global decisions immediately.

## Choosing a direction without comparisons

Let M have size n > 0 and rank r. Choose A maximising |A| − 2r(A).
Put h = |A| and a = r(A). Consider

| Instance | Rank | Meaning of a local winner |
|---|---:|---|
| M/A on E − A | r−a | Global winner |
| (M restricted to A)* in reversed order | h−a | Global loser |

For the first row, a label raising rank over A plus all cheaper labels
outside A also raises rank over just the cheaper labels. For the second,
a rejection in the restriction remains a rejection globally. We never
commit to contracting all of A in the original instance.

Each row splits into two independent sets by the matroid partition
argument in [the earlier reduction](../../THEORY.md#two-deterministic-reductions).
Indeed for X outside A, compare with A ∪ X to get
|X| ≤ 2(r(A ∪ X) − a). For X inside A, compare with A − X to get
|X| ≤ 2(|X| + r(A − X) − a). In either row the right side is twice
the local rank of X.

Choose the larger rank q. Comparing A with the empty and full sets gives

    h ≤ 2(h−a),        n−h ≤ 2(r−a),        n ≤ 4q.

Extend each independent part to a basis using fresh parallel copies
of original labels from a basis extension. Put all copies last in
the local order, breaking ties by label. The originals already span,
so every optimum label is real. In the reversed row the copies go last
*after* reversing. The two extended bases partition the padded ground set.

Call the procedure once. Contract returned winners from the first row
or delete returned losers from the second row. Recompute everything on
the residual minor. The true optimum with contracted labels removed is
optimal there, since a better completion would improve the original basis.

## Cost

With w decisions the current size is at most 4q ≤ 4kw. The padded
input size is 2q ≤ 2kw. Summing over rounds gives at most 4kn total
original sizes and 2kn total padded sizes since each label leaves once.
The latter proves the comparison bound.

The same proof works in expectation for sound randomised calls with
conditional mean progress at least q/k and conditional mean comparison
cost at most 2cq. Sum the conditional inequalities through any fixed
number of rounds. The expected total active size is bounded by 4kn,
so nontermination has probability zero. Monotone convergence gives
the expected comparison bound. No independence between cost and progress
within a call is needed.

## Scope

[PartialStep.lean](../../LinearMatroid/PartialStep.lean) checks the numerical
rank inequalities, local greedy implications, excess arithmetic and
deterministic summation under their stated hypotheses. The partition
theorem, duality, padding construction, reduction as a whole and randomised
extension remain written arguments. The missing algorithmic step is
finding the promised winners on two supplied bases with linear comparisons.

[Random minors](../sampling/RANDOM_MINOR.md) give a related guarantee for improving
a candidate basis, with an explicit distinction from safe contraction.

[Nearly equal prefix ranks](../pivots/FLAT_PREFIX.md) further reduces this task
to inputs where every cheap prefix has rank within an arbitrarily
small constant times the ground size of half its cardinality.
