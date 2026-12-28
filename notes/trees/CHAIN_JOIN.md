# One deterministic transcript for many hidden orders

Lay out n labels in any public order. An increasing subsequence of
that layout may be hidden among arbitrarily interleaved junk. For
each fixed ε > 0, **one deterministically constructed sorted list C
misses at most εn members of every increasing subsequence**, using
Oε(n) weight comparisons. The same list works for all decreasing
subsequences. The guarantee holds simultaneously for every weight
order consistent with the transcript. Search on partial orders is free.

This is a special case of a more flexible theorem below. The
[random hidden-chain algorithm](../lower-bounds/HIDDEN_CHAIN.md) allows arbitrary
menus but gives an expectation for each true list. Here we exploit
a public tree to make the guarantee simultaneous. In particular we
can choose local lists *after* the comparisons and need not specify
how their elements interleave globally.

[Local peeling](LOCAL_PEEL.md) handles arbitrary shuffles of a fixed
number of monotone subsequences and removes the alternating example
below as an obstacle.

## Switches on a tree

Pad the layout on the right with empty leaves to a complete binary
tree on N < 2n leaves. Use positive n and break ties by label.
Given a set S, read it in true increasing weight order. At node v
of height h, restrict the word to its subtree and label each letter
by its child. Write r_v(S) for the number of changes of child between
consecutive letters, zero for length at most one.

For any disjoint layout intervals choose one subset S_i per interval.
They need not fill their intervals. Put

    A = Σ_i Σ_v h(v)^5 r_v(S_i).

For each fixed D and ε, deterministic O_{D,ε}(n) comparisons suffice
so that **simultaneously** for every such choice with A ≤ Dn, deleting
at most εn labels in total leaves each S_i a chain in the transcript.
This means every pair of remaining members of the same list is ordered
by the comparisons. Paths can use any labels.

With just one list the final extraction below gives an explicit C
working simultaneously for all S of cost at most Dn. For multiple
intervals the guarantee is local. There is no promise that their union
is a chain. For example consecutive pairs of positions can each be
ordered locally, with completely unconstrained global interleaving.

If each node sees at most a constant number of switches, the condition
holds since Σ h⁵/2ʰ converges. This includes arbitrary hidden swaps of
children throughout the tree before taking a subsequence. More generally
even O(2ʰ/h⁷) switches at height h suffice. In a family on disjoint
intervals at most one list can switch at each node, since a switching
interval contains both positions bordering the child cut.

## Construction

Choose a sufficiently large constant H. Sort each maximal subtree of
height at most H. Process larger nodes bottom up. At height h put

    s = 2ʰ,    t = h²,    L = ⌈s/t⌉.

Use only comparisons already made when looking for chains. In each
child peel disjoint certified chains of length at least L until the
remaining poset has height less than L. Work in the transitive closure,
so discarding a label locally never destroys a known inequality.
All labels are available again at the next node.

Partition each peeled chain consecutively into packs of size t, allowing
a short last pack. Merge the sorted lists of pack endpoints from all
chains at this node. These are the only new comparisons. There are at
most s/L ≤ h² chains and at most 2(s/t + h²) endpoints. Balanced merging
therefore costs O((s/h² + h²) log(2h)) comparisons. Summing over
N/2ʰ nodes at each height gives O(n) comparisons above the cutoff.
Sorting below the cutoff costs O(nH).

## Why trimming works

At a node inherit the already certified parts of each hidden list
from its children. Leave all lists confined to one child alone. For
the single list crossing the cut, discard its remaining labels in
the two residual posets. These cost less than 2L, in fact at most
2(L−1), since each child's surviving list is a chain.

Place a cut in true weight order immediately after each switch's
earlier letter in the original restricted list. Discard surviving
labels in packs straddling any cut. One cut meets at most one pack
per peeled chain. The extra loss is at most

    t (s/L) r_v ≤ h⁴ r_v.

For survivors a < b in different children there is a switch cut
between them. Neither pack straddles it. Hence a is at most its
pack maximum, which the merge certifies below the minimum of b's
pack, which is at most b. This proves the induction.

The total loss above height H is at most

    2N Σ_{h>H} 1/h² + A/H ≤ (4+D)n/H.

This calculation uses the original lists regardless of which
switches survive. Take H ≥ 2(4+D)/ε. For a single hidden list
peel chains once more at the root of length at least ⌈εn/2⌉.
Merge those at most 2/ε chains completely to form C. The residual
before this merge misses less than εn/2 of any certified chain.
The list C is determined by the transcript alone.

## Two uses for arbitrary matroids

**Certified progress.** After any preparation choose any public layout.
Use the single-list construction and then [certify the sorted
subset](../entropy/CHAIN_SANDWICH.md) with b ≥ 3/ε. For each compatible order
and every S of cost ≤ Dn in that order, all but at most 2εn members
of S now have irrevocably determined membership in the optimum.
We know the certified labels without knowing S. If a linear-sized
such set always exists after a deterministic linear preparation
on each minor, this gives **deterministic linear optimisation** by
contracting certified winners and deleting certified losers. The
same argument with expected progress works with random preparation.

**Local disagreements.** Take any two compatible orders and their
[feasible inversion matching](../exchanges/EXCHANGE_PACKING.md#a-feasible-inversion-matching).
Pick any submatching whose endpoints can be grouped into disjoint
layout intervals with both ends of each selected pair in the same
group. If the endpoint lists in the first order have A ≤ Dn, the
submatching has at most εn edges. Otherwise a whole pair survives
the trimming, contradicting inversion. This needs no information
about how the groups interleave in weight order. It also works for
any matching of reversed comparisons without a matroid.

For instance, a sufficient condition on each minor for expected
linear comparisons is that whenever two orders differ by more than
n/96 winners, some such submatching has at least αn edges for fixed
α > 0 and D. Choose ε < α, predict the optimum of any completion
and use [exact repair](../repair/PREDICT.md). Only pairs of orders compatible
with any initial linear preparation need satisfy the hypothesis.

The gap for [interval jobs](RANGE_RELEASE.md) is real. Even a fully
nested inversion matching can alternate left and right at the root
on every pair. For example use nested windows [i,2m+1−i] for i from 1
to m. In the first order read the pairs of endpoints from the outermost
in, left then right, and in the second reverse each pair internally.
Only the first j jobs can use the outermost j pairs, and one slot
from each pair can serve its own job. Thus the sets of left and right
endpoints respectively are optimal. The only inversions
are those pairs. Any interval containing a pair crosses the middle,
so only one group is possible and k pairs give 2k−1 switches there.
Thus noncrossing alone does not supply the local hypothesis. This
example itself is easy by nested quotas. The general linear bound
remains open.

## Checks

[scripts/chain_join.py](../../scripts/chain_join.py) implements the comparison procedure
with configurable height cutoff and root chain threshold. It uses
expensive transitive closures. [Lean](../../LinearMatroid/ChainJoin.lean)
verifies the join, single-cut pack charge and residual height argument.
The asymptotic sums and matroid applications are written proofs.
[The checker](../../scripts/check_chain_join.py) exhausts 155,136 hidden subsets
across 48 seeded orders with small test parameters. It also reconstructs
reachability from the executable's actual comparison calls.
