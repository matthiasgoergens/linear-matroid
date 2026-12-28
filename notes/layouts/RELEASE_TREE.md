# From a release chain to a release tree

For a fixed starting basis B and free set A the problem is

    N(A) = (M / (B − A)) restricted to A.

For A contained in D, obtain N(A) from N(D) by freezing D − A to B.
This is just commutation of deletion and contraction on disjoint sets.
Along a chain, release is exactly the reverse of recursively sampling
these minors. It is ordinary restriction sampling only when there are
no contractions. The [batch bound](RELEASE_BATCH.md) concerns the
additional requirement of answering every checkpoint. It assumes a
static solver for its comparison upper bound.

## A branching query

Put the labels at the leaves of a tree. For each node v with leaf set
A_v ask for the optimum of N(A_v). Each child freezes the other branches
of the parent back to B. In particular the two child answers refer to
different hypothetical completions. Their union need not be optimal at
the parent. This differs from successively freeing both branches in a
single run, and from simply truncating each child at its own capacity.

Suppose the sets A_v align with a laminar upper-quota presentation.
Redundant nodes may be inserted wherever they preserve laminarity.
Write G for the global minimum basis, and set

    k_v = |B ∩ A_v|,     g_v = |G ∩ A_v|.

Let R_v be the increasing greedy list in the subtree before imposing
strict ancestor capacities. Equivalently merge child lists and truncate
to the node capacity. This follows by greedy since the first rejected
item of a child cannot become available by imposing further upper bounds.

**Two prefixes.** The query at v returns the first k_v of R_v.
The global solution inside v consists of the first g_v of R_v.

Indeed, disjoint quotas are unaffected and every strict ancestor has
room for at least k_v after accounting for frozen B labels. The total
basis size forces exactly k_v local choices. For the second claim, every
ancestor truncation preserves a prefix of each child list. Thus only
the band between the two counts changes. This statement is valid even
for highly unbalanced trees. A pair of counts alone does not identify
the labels in that band.

## Answering all nodes using short boundary lists

Here is one sufficient condition with an example where it holds.
Start with the global solution G. This is a result about the extra
cost of the whole trace, not a way of computing G from nothing.

At node v store up to h_v labels on either side of g_v in R_v. Store
the selected side dearest first and the unselected side cheapest first.
The length of R_v is known from ranks. Leaves are immediate. At a join,
merge child bands separately on each side and keep the required prefix
on each side. On the unselected side truncate also to |R_v| − g_v.
This works because the selected parts from the children together form
the selected part of the parent, and the parent's remaining candidates
are the cheapest part of the merged child remainders.

If a child has omitted labels on a side and its last stored label on
that side is taken by the merge, rebuild the node by sorting its labels.
This conservative test detects every possible missing candidate. If the
requested prefix is too short for an omitted label to enter, triggering
a needless rebuild is harmless. A too-small merged list necessarily
takes the last stored label of a truncated child. Use positive caps.
Also rebuild if |k_v − g_v| > h_v. Otherwise add or remove the indicated
number of boundary labels from G inside the node. Retain just the bands
after rebuilding. No sorting of the interior is needed on success.

## Random grouping theorem

Suppose a rank quota truncates a direct sum of groups of at most d
labels each, with d constant. Allow arbitrary internal matroids on each
group. Fix weights and B arbitrarily **before** random grouping. Build
a uniform random permutation of the groups and recursively halve by
group count. Request the optimum at every subtree of groups.

**Theorem.** All answers together take O(n) expected comparisons.
This includes uniform matroids, the pair example, and bounded-size
laminar branches under one root. The tree contains Θ(n) nodes for fixed
d and a direct scan of each subtree can cost Θ(n log n).

For each group form its local greedy list by sorting. The global basis
is the cheapest r members of their union, found by linear selection.
This follows by applying the root truncation after direct-sum greedy.
Use the full merged list even at the root before applying its final
quota. The two-prefix proof applies equally to these groups.

For a node of s groups use h(s) = ceil(s^(3/4)). The discrepancy k−g
is the sum over a uniform s-subset of the group discrepancies, bounded
in absolute value by d individually and summing to zero globally.
It has mean zero and variance at most d²s by sampling without
replacement. Thus the probability of a query exceeding its band is
O_d(s^(−1/2)).

For merge overflow, condition on the groups in a parent. Its true
boundary list on a given side is fixed, with at most h(s) labels.
For a child of t groups, the number of these labels in that child
has mean at most (t/s)h(s) and variance at most d h(s). Indeed each
group contributes between zero and d, the total is at most h(s), and
distinct inclusion indicators have nonpositive covariance. The earliest triggered
merge sentinel on that side guarantees that the first h(t) labels of its child belong to
the true parent prefix. To see this, use the earliest triggered sentinel
in the merged order. No omitted label precedes it, since such a label
would have an earlier triggered sentinel. Apply this argument to the
earliest trigger only. The event is therefore covered by the union of
the four child/side count events. For t = floor(s/2) or ceil(s/2),
h(t) − (t/s)h(s) is Ω(h(s)) for large s since 2^(−3/4) > 1/2.
Chebyshev bounds the trigger probability by O_d(1/h(s)). Small nodes
can be sorted directly.

Ordinary merge cost is O(h(s)). Rebuilding costs O_d(s log(2s)),
so the expected node cost is O_d(s^(3/4) + sqrt(s) log(2s)).
Dividing by s and summing along a leaf path gives a convergent geometric
sum with a logarithmic factor. This proves the comparison bound.
Explicitly writing every answer can cost more.

For arbitrary fixed laminar trees the two-prefix property still holds.
The variance arguments need random mixing, which an existing hierarchy
may not allow. I have no general all-node linear bound from this argument.

## Scope

[ReleaseTree.lean](../../LinearMatroid/ReleaseTree.lean) checks prefix projection,
the band identity and elementary capacity and sentinel inequalities.
The probabilistic theorem and the full tree reduction are written proofs.
[scripts/check_tree_release.py](../../scripts/check_tree_release.py) checks the band calculation
against direct frozen greedy on random aligned laminar trees, using
floor rather than ceiling for a stricter cap and a supplied global answer.
