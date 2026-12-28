# Hierarchical quotas on repeated keys, with no height dependence

Let L occurrences carry n ≥ 1 weight labels in unknown order. A label
can occur in any number of different subtrees. Break ties by public
occurrence ID. Given lower and upper quotas on any laminar family,
find a canonical optimal feasible set of prescribed size r.

**Theorem (written proof).** On every input the expected comparison
count is

    O(n log₂(2 + min(r,L−r)/n)),

also capped by sorting the n labels. This covers a batch of instances
on shared labels by making each root quota exact and joining the trees.
The dependence is sharp in the worst family. Only weight comparisons
are charged. The graph subroutine can use expensive structural searches.

The idea is to pay for all short local orders simultaneously. We can
then afford a much larger sampling stride than in the ordinary
[two-ended solver](../heaps/TWO_SIDED.md). Take **two** samples on the same
tree so the unsolved part consists entirely of rounding losses.

## First pay for length L

Maximise, treating larger keys as better. Compile the quotas to a
closed destructive meld tree as in [the ordinary solver](../heaps/TWO_SIDED.md).
Each batch melds child outputs, adds fresh occurrences, rejects K
minima, then accepts enough maxima to leave N live. The root leaves
none. All sizes are known without weights. Put

    a = max(2, ceil(L/n)),       B = a².

Use the [six-batch lemma](../heaps/TWOPATH.md) to compress the tree into
h ≤ 18L/B batches when L > B. We need a little more than its comparison
count. The **sets on which to ask all pairs are fixed before any
comparison**. Binarise structurally. At terminal subtrees take all
local occurrences. Along each path with one large input collect all
occurrences of the small side subtrees, closing by accumulated size,
at forks and at the root. No group includes the large input. Each
group has size at most 2B and groups are disjoint. The formal extreme
runs at a closure use only the incoming size and local orders.
Although the fresh lists emitted depend on those orders, each lies
inside its own group. Pure joins need no rounding or comparisons.

Ask the union of the local cliques on weight labels, dropping loops.
There are at most BL edges. For L ≤ B just use one clique and finish
directly. In either case the [graph bound](BUCKET_GRAPH.md)
costs expected O(n log₂(2+BL/n)) = O(n log₂(2+L/n)).
We now know every sorted fresh list without sorting any large live bag.

## Spend the rounding allowance twice

In each sorted fresh list take positions 1, 1+a, 1+2a, ….
Meld sampled child outputs, reject floor(K/a) minima and accept enough
maxima to leave ceil(N/a) live. Solve this closed sample by the
[ordinary linear algorithm](../heaps/DIRECT.md). For each rejected representative
mark it and up to a−1 **preceding** occurrences in its own fresh list.

Why does this work? For every initial segment of the strict order,
let q,p count full and sampled occurrences in it at a boundary.
Taking first representatives gives q ≤ ap on arrivals and meld adds
the inequalities. Applying it to total inputs shows the sample has
room for floor(K/a) rejections plus ceil(N/a) survivors. The invariant
persists since

    min(N,(q−K)₊) ≤ a min(ceil(N/a),(p−floor(K/a))₊).

Follow a representative y until it is rejected. At every earlier
batch on this path it survives. Strictly below y, after minimum pops
there are fewer than ceil(N/a) sample items and hence fewer than N
full items. No full maximum pop there can take an item at or below y.
At the rejecting batch the initial segment **through** y contains at
most floor(K/a) sample inputs and hence at most K full inputs.
All marks entered with y, so they were rejected here or earlier.

Now swap the two pop counts at every batch and reverse the whole
order including IDs. The middle live bag stays identical and accepted
and rejected sets swap. Repeat the sampling procedure on this very
same decomposition with the fresh lists reversed. The new marks
certify original acceptances. The two sets of marks are disjoint.

For one orientation let d count full rejections, p sample rejections,
s sample occurrences and z marks. There is one floor loss per batch
and at most one short marked group per fresh list. Thus

    as ≤ L + (a−1)h,     d ≤ ap + (a−1)h,     ap ≤ z + (a−1)h.

Since a²h ≤ 18L and L ≤ an, we have ah ≤ 18n. Each sample has
at most 19n occurrences. Summing the missed marks in both directions
leaves at most 4(a−1)h ≤ 72n occurrences.

Fix the marks in the **original** quota tree. Subtract fixed winners
from its bounds and remove all fixed occurrences. The canonical optimum
is still feasible and every residual competitor extends to an original
competitor. This avoids any need for the compressed tree to preserve
all feasible solutions. Solve the residual by the ordinary algorithm.
The two samples and residual together cost O(n) further comparisons.

## Replace length by rank

Apply the [length-to-rank transfer](SPAN_BATCH.md#from-occurrence-count-to-rank).
The fixed-size feasible sets are matroid bases by [tree pairing](../heaps/TWO_SIDED.md#why-this-is-a-matroid-problem).
To restrict, delete omitted occurrences one at a time. If an occurrence
is avoidable fix it out. Otherwise it is a coloop, so fix it in and
decrease the target size. Both operations preserve interval quotas.
These tests are structural. To use corank, complement the quotas and
reverse the full order first.

For sharpness partition the labels into blocks of size b ≥ 2. For
each unordered pair within a block make a fresh two-occurrence team
containing the two labels and demand one winner. Then r = L/2 =
n(b−1)/2. The unordered winning IDs sort every block, requiring
Ω(n log b) expected comparisons on some input by the uniform
permutation lower bound. For small positive rank a single maximum
already costs n−1 comparisons. Rank zero or corank zero is free.

## Checks

[TwoScale](../../LinearMatroid/TwoScale.lean) proves the general stride
schedule, invariant and local guards. [SharedQuota.residual](../../LinearMatroid/SharedQuota.lean)
checks the simultaneous size accounting with slightly relaxed slack.
Run `python3 -B scripts/check_shared_quota.py` to compare both marks and the
reconstructed answer to exact evaluation. The test uses sorting for
subsolves. The shared graph and random recursion are not verified
end to end in Lean.
