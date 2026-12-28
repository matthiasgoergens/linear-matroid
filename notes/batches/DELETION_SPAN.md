# One report survives every allowed deletion

[Prepaying demands](CONTEXT_HEIGHT.md) can reduce the joint height
at a single additive charge across all the blocks.

We can protect a comparison span against deleting any d groups,
even with overlapping groups. This gives a two-call algorithm for
**many pilots with separate exceptions**. In the second call the
same cells serve all combinations of pilot choices. The relevant
parameter is how often a new cell can matter to *some* choice.
There is no requirement that a single common pilot work everywhere.

## A closure lemma

Take any closure operator c on directed comparison cells and public
groups of cells. On a fixed order let X be the true cells in the
union of the groups. Let H be the maximum length of a list from X
in which each cell escapes c of its predecessors. Write C(U) for
the union of groups in U. We want Q ⊆ X such that

    c(Q ∩ C(U)) = c(X ∩ C(U))

simultaneously for every U obtained by omitting at most d groups.

**Theorem.** One [closure span](CLOSURE_SPAN.md) suffices, with
expected O(n log₂(2 + (d+1)H/n)) comparisons on n keys. H need
not be known. All stated answers are exact on every completed run.
Unweighted computation may be exponential.

Close a cell x over A when, for every allowed U containing x in
C(U), it belongs to c(A ∩ C(U)). This is extensive and monotone.
For idempotence, the first closure restricted to C(U) lies inside
c(A ∩ C(U)), so another application adds nothing. Thus spanning
for this new closure gives exactly the desired guarantee.

Fix a legal list for the new closure. For each step choose a
witness U, then one owner of the new cell in U. In the **proof
only** retain groups independently with probability p = 1/(d+1).
A step survives if its chosen owner is retained and all groups
outside its witness U are missed. For d ≥ 1 its probability is
at least

    p(1−p)^d ≥ 1/(e(d+1)).

For d = 0 retain everything. Every surviving step is in the union
of the sampled groups, and all earlier survivors belong to this
step's C(U), since the sample is contained in U. Hence the surviving
subsequence is legal for c itself. Its length is at most H.
Taking expectations bounds the original list length by e(d+1)H.
No independence between different steps is needed.

The order of this factor is sharp for height. For each of H
resources make d+1 active cells with distinct owners, one group per
cell. A cell is redundant if its resource was seen. Every cell can
be made useful by deleting the owners of preceding copies of that
resource. The protected height is (d+1)H.

More generally any distribution on probes (cell sets) works if
for every allowed mask M and active x in M there is probability
at least ρ of including x and lying entirely inside M. The bound
is H/ρ. Probes need not themselves be allowed masks.

## Several tasks in one span

Intersect the closures pointwise. An intersection of closure
operators is a closure operator by the same idempotence proof.
Assign each step of a legal list to any closure witnessing the step.
The subsequence assigned to each one is legal there by monotonicity.
Thus heights add, even when groups, cells and keys overlap. A report
for the intersection spans for every task.

For a normalised monotone integer submodular f, use the closure
defined by zero marginal. A legal step costs at least one unit.
Truncating at t bounds H by t. Thus the [local theorem](LOCAL_ANCHOR.md)
now takes **one** span with budget Σ_B a_B t_B instead of two
with Σ_B a_B² t_B, for the stated near-complete pieces with fewer
than a_B omissions. The older random colours can offer extra pieces.

## Two calls for many pilots

Keep the notation of the [shared pilot](SHARED_PILOT.md). Group i
demands Xᵢ, its true comparison cells, and X(U) is their union over U.
Set g(U) = f(X(U)). The objective is the benefit of a union of
groups minus g of that union. Benefit need only be publicly evaluable.

1. For each pilot J specify at most d_J omissions and a strict
   cost cap s_J. In one call learn every choice A ⊆ J within the
   omission allowance with g(A) < s_J. Indeed apply the lemma
   to f truncated at s_J. The restricted report tests the cap
   exactly and spans the full demand if it passes. A pilot can
   also have an explicit skip option. Set

       D = Σ_J (d_J+1) s_J.

2. Form contexts P by taking unions of permitted pilot choices.
   Allow any publicly specified compatibility constraints. For
   each block B one may use just some of the chosen pilots,
   specified in advance. Let P_B be that subunion. We have a
   report Y for X(P_B) by union of the appropriate reports.
   For this choice and this block take the zero-marginal closure of

       h(D') = min(t_B, f(Y ∪ D') − f(Y)).

   Intersect these closures over **all** permitted choices for B.
   Let H_B be its height on the active cells of B. Protect this
   intersection against fewer than a_B omissions in B and batch
   all blocks in the second call. Set

       L = Σ_B a_B H_B.

The expected comparison bound is O(n log₂(2 + (D+L)/n)) on the
fixed order for fixed compatibility rules. Although Y can vary
between runs, f(Y ∪ D') = f(X(P_B) ∪ D') for every extension D'
by diminishing returns. Thus the conditional functions and H_B
are intrinsic. Use fresh randomness in the second call.

We can now optimise **exactly** over every permitted pilot choice
and unions of any pieces U ⊆ B with fewer than a_B omissions and

    g(P_B ∪ U) − g(P_B) < t_B.

For each passing piece the restricted second report spans its
demands in the presence of X(P_B). It still does so with all the
other selected pilots and pieces present, by diminishing returns.
Replace one piece at a time, then replace the pilots. This gives
a spanning subset of the true demands of the final union and
therefore its exact cost. In the slot application take the
[largest optimal right set](ROW_ANCHOR.md#recovering-actual-purchases)
to recover actual purchases. No loss in score is needed.

The algorithm can enumerate pilot combinations in the free
structural work. The comparison bound charges no separate call
per combination. Without a cap on a pilot, replace s_J in D by
g(J), using the untruncated closure.

## What controls H_B?

Write F for the active cells of B. Each of the following suffices.

* H_B ≤ f(F), since a positive conditional marginal is positive
  without conditioning. Also H_B ≤ t_B times the number of distinct
  conditional closures.
* If every context spans a common set K, then
  H_B ≤ f(K ∪ F) − f(K). K need not be known. For every step
  witnessing a positive marginal, adjoining K to its context
  changes no cost. Removing the context but leaving K cannot
  decrease the marginal.
* More generally, if some distribution on contexts gives every
  possible legal step (including its prefix) probability at least
  ρ of being useful, H_B ≤ t_B/ρ. Count the expected number of
  positive increments of the sampled truncated function on that
  list. This distribution is only for analysis.

For a concrete example let f count resources covered, with an
arbitrary number r of pilots. Pilot j has three groups. Two demand
the same private resource j, and the third demands another resource
j'. Require exactly one omission per pilot. There are 2^r distinct
paid sets, but every context buys all r unprimed resources.
Each of b blocks has rows demanding all r unprimed resources and
one row demanding also its own extra resource. Take a_B = 2 and
t_B = 1, using all pilots in every block. Then H_B = 1. With
s_J = 3 we get D+L = O(r+b), even though testing local ranks
without the shared purchases would count r resources in each
block. These demands can be realised by one active comparison per
resource, shared across groups. This illustrates the parameter
for the abstract problem.

There is also a real obstruction. Let a block have one active cell
per resource, with t_B = 1. Allow contexts each buying all but
one resource, with every omission possible. Each conditional
height is one, yet their intersection has height equal to the
number of resources. In any order each new cell is useful to
the context missing just its resource. This is a limit of the
simultaneous guarantee. It leaves open how to find one good
context without learning all its alternatives.

## Verification

[Lean](../../LinearMatroid/DeletionSpan.lean) proves the closure laws and
the probe bound for a finite multiset of probes. Clearing the common
denominator realises the independent sampling law above.
[The checker](../../scripts/check_deletion_span.py) enumerates legal prefixes
on small binary ranks with overlapping groups, several contexts and
varying caps. It checks the height inequality and 20,820 below-cap
report extensions across 500 seeded instances. The sampling law,
two calls and cost analysis are written reductions to closure span.
