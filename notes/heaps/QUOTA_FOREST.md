# Scheduling jobs on a tree of quotas

The [nested scheduling identity](QUOTA_SCHEDULE.md) extends to
laminar relaxations. The objective is still the total rank error on
a list of arbitrary sets Fᵢ of a matroid M. In a hierarchy we must
allow one row to use **several disjoint quotas**.

## The game

Partition each row Fᵢ into nonempty pieces, giving each piece a
separate slot. Arrange all slots in a rooted forest. Require only
that slots releasing the same label are comparable by ancestry,
even when the label occurs in many different rows. A path is
allowed and unary vertices are allowed.

Release one job per label in each piece. A job can run in its
own slot or in an ancestor. Each slot can run an independent set
of labels of M, with no repetitions inside the slot.

**Theorem.** Minimise the maximum number of jobs that can run,
over the choice of pieces and forest. Subtract ∑ r(Fᵢ). The result
is exactly the minimum of

    ∑ [r_N(Fᵢ) − r_M(Fᵢ)]

over all laminar matroid relaxations N. In particular the baseline
is computed **before splitting**. Splitting across a dependency may
already cost extra jobs without any waiting.

For two disjoint parallel pairs, one per row, use two incomparable
slots. No job can wait and the surplus is zero. In the nested
problem either ordering costs one.

## From a schedule to quotas

Use precisely the [reachable jobs](QUOTA_SCHEDULE.md#the-fixed-order-identity)
of a maximum schedule. The swap proof uses only eligibility and
independence within a slot and therefore applies unchanged.
For slot v let Aᵥ be the labels of reachable jobs eligible there.
These sets grow towards the root and are disjoint on incomparable
vertices. Indeed two releases of a common label lie on one path,
and so do all slots eligible to run either job.

Writing Pᵥ for the piece at v, the maximum number run is

    ∑ᵥ [r(Aᵥ) + |Pᵥ outside Aᵥ|].

As before, the upper bound follows from nesting along eligibility
paths, and the reachable jobs saturate every slot in the bound.

Impose the actual rank quotas on the Aᵥ and the whole ground set.
This gives a laminar relaxation. Each original row has relaxed rank
at most the sum of the displayed terms over its pieces, since each
piece is bounded separately. This proves one inequality.

## From quotas to a schedule

Take any laminar relaxation and tighten its quotas to true ranks.
Add the whole ground set and all singletons, also at true ranks.
All these operations preserve relaxation and cannot increase error.

For each row independently start at the root. A node contributes
the smaller of its quota and the sum of child contributions.
This computes rank on the row by disjoint union and truncation,
with singleton contributions zero or one according to presence
and rank. Stop at any node attaining its quota, descending when
the child sum is smaller. Ignore empty parts. The stopped nodes
partition the row by intersection, and their quotas sum to its
relaxed rank.

Make a slot for each such use of a node. Order uses of the same
node in an arbitrary chain and order strict ancestors above all
uses of their descendants. The result is a forest since every
slot's strict upper set is a chain. Repeated labels satisfy the
path condition. Every job eligible in a slot belongs to its
associated node, so no slot can run more jobs than that node's
quota. Summing proves the reverse inequality.

## Prediction and computation

The integer and clipped versions of the [nested result](QUOTA_SCHEDULE.md)
apply verbatim. For clipped loss delete **whole rows**, then choose
pieces and a forest with zero surplus on the retained rows. Equivalently
charge one per discarded row and add the remaining surplus.

For a prior over arbitrary matroid inputs with fixed ground set
and matroid, take the weighted list of true loser prefixes as in
the nested argument. A minimum deletion mass of D gives at most D
expected missed winners using one [laminar solve](DIRECT.md).
Optimising the forest can use exhaustive unweighted work. The
[two-triangle prior](../trees/CROSSING_PREFIX.md#consequences-and-a-limitation)
has D = n/10. Allowing several overlapping trees removes that
obstruction.

[Lean](../../LinearMatroid/QuotaForest.lean) checks nesting, disjointness
on incomparable branches, the charge at release and the row bound.
The maximum-schedule exchange lemmas are in
[QuotaSchedule.lean](../../LinearMatroid/QuotaSchedule.lean). The two
constructions linking the optimisation problems are written proofs.
Run `python3 -B scripts/check_quota_forest.py` to compare exhaustive piece
and slot searches with a separate binary-tree dynamic program on
854 small inputs, including two six-release regression cases. The latter may restrict attention to binary trees
since completing a laminar family with true rank quotas never increases
its error.
