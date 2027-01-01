# Trim an assignment from both ends

There are jobs and real items, with one additional private fallback
per job. Minimise the cost of the chosen item set, matching every
job. Use a strict order on all n items, including fallbacks. Keep
every fallback edge. In addition choose nonnegative budgets

* tᵢ per job i, retaining its tᵢ cheapest eligible real items,
* uₓ per real item x, retaining its uₓ dearest adjacent fallbacks
  (keep the edges from x to the corresponding jobs).

Take the **union**. With total budget O(n), both batches of
[unordered selection](../batches/BATCH_SELECTION.md) and the exact
[sparse assignment solve](../adaptive-tests/ADAPTIVE_BALLS.md)
take expected O(n) comparisons. The graph in the solve can depend
on the comparisons. Conditional on its construction, use fresh
coins for a solver valid on every order. The budgets may also
depend on an earlier transcript.

Fix any optimal assignment. Write I for the jobs not using their
fallbacks and J for the chosen real items. In the public eligibility
graph induced on I and J, let rᵢ and cₓ be the two degrees.
For an assigned real edge ix,

1. Every cheaper real neighbour of i is in J. Otherwise replace x
   with that neighbour.
2. Every adjacent fallback dearer than the fallback of i belongs
   to a job in I. Otherwise move x to that job and give i its own
   fallback, replacing the dearer one.

Thus rᵢ ≤ tᵢ **or** cₓ ≤ uₓ suffices to retain this edge. The
algorithm never needs to know the changed submatrix. In particular
unit lists work if it is an induced matching, even if both public
degrees are huge. The [disjoint switches](../lower-bounds/DISJOINT_SWITCHES.md)
show why the edges of those lists cannot in general be fixed in
advance. The first test alone applies also without private fallbacks,
with J the entire optimum on a fixed maximum assignable set of jobs.

## A loss of one per omitted assignment edge

If e assigned edges were omitted, the trimmed optimum has at most
e missing winners and at most e extra winners. This also applies
to arbitrary edge trimming, even if the rank drops.

Add back only those e edges. The augmented graph has the original
optimum since it admits the witness assignment and adds nothing
outside the full graph. Remove the e affected jobs altogether
from both trimmed and augmented graphs, obtaining a common graph.
Adding a job preserves every previous greedy winner and adds at
most one. For example, treat an extra private dummy as occupying
that job by contraction, then release it and delete the dummy.
Contraction can only suppress other winners, and deletion can only
restore them. The rank increases by at most one. Consequently the
common greedy set lies inside both answers with at most e additional
items on either side. It is important to compare through the
augmented graph: other omitted edges need not be harmless after
removing jobs from the original instance.

Finally apply [single prediction repair](../repair/SAMPLE_POTENTIAL.md)
with the [current general solver](../general/FUTURE_TREES.md) to
the trimmed mask on the full matroid. For H = 1+log* n and
L = ⌈H log₂(2H)⌉, total expected comparisons for linear budgets are

    O(n + e L (1 + log₂ min(L,n/e))).

Use zero for the second term at e = 0, and take the best optimal
assignment in hindsight. This bound holds on every order without
knowing e. It gives linear comparisons even with O(n/(L log₂(2L)))
exceptional matched edges. The result is instance-sensitive. In a
large complete rectangle this trimming alone can omit most of an
optimal matching, although ordinary selection solves that case.

[Lean](../../LinearMatroid/SwitchLists.lean) checks the list and
loss inequalities. A [small check](../../scripts/check_switch_lists.py)
examines 7,848 optimal assignments across two jobs and three real
items, including 168 with omissions. The exchange and comparison
arguments are written proofs.

[Slot shortlists](SLOT_LISTS.md) combine trimming and component losses without computing the full matching prediction.
