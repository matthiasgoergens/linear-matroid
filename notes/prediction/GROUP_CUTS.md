# Learn one unknown cutoff per group

[Rounding outwards](../sampling/OUTWARD_CUTS.md) preserves certified rejection rules and avoids the factor g for prediction at fixed additive tolerance.

Partition the labels of an arbitrary matroid into g nonempty groups.
Within each group imagine listing the labels from cheapest to dearest,
breaking ties publicly. Mark each label by its membership in the global
minimum basis G. How far are these strings from runs of ones followed
by runs of zeros?

Let d be the minimum number of bits to change, summed over groups.
The cutoffs can be different in every group, can depend on all the
prices and need not give a feasible set. We know neither d nor the
cutoffs. Only weight comparisons cost anything.

**Result.** In O(n log₂(2g)) worst-case comparisons we can predict G
with expected Hamming error at most (48g+2)d on each order. When d
is zero the prediction is always exact. The groups may be chosen
after earlier comparisons. This bound excludes finding them.

For example, take the firsts and extras of the
[two-cut forecast](../projections/QUOTA_FORECAST.md). Forget the
cap on extras, the common lift and even the auxiliary matroid.
Just keep the two colours. If some pair of cutoffs makes few mistakes,
we can still use it up to a constant factor. This costs more in error
than using a known cap. Even the uniform matroid can require wildly
different counts from the two colours on different orders.

For exact recovery use [single prediction repair](../repair/SAMPLE_POTENTIAL.md)
with the [general solver](../general/FUTURE_TREES.md). Put H = 1+log* n,
L = ⌈H log₂(2H)⌉ and P = L(1+log₂ L). The resulting Las Vegas bound is

    O(n log₂(2g) + P g d)

expected comparisons, without a promise or a supplied error estimate.
In particular for fixed g and d = O(n/P) this is linear. There is no
condition on the minors used in repair. The result leaves open how to
find useful groups on general inputs.

## A vote that retires only the outer quarter

Split groups arbitrarily into chunks of size w = ⌈n/g⌉, padding each
short final chunk with publicly dearer loops. There are b ≤ 2g chunks
and bw = O(n). A hidden best group prefix mask restricts to prefixes
in all chunks, excluding the padding. Fix this benchmark T throughout.

Maintain equally long chunks in a common minor. Initially the minor is
the padded matroid. At width m ≥ 4 do the following in parallel.

1. In each chunk separate the cheapest and dearest a = ⌊m/4⌋
   labels by ordinary linear selection.
2. Sample three times independently with replacement from the remaining
   middle of each chunk. Determine whether each draw wins in the
   **current minor**. Sort the distinct probes together and locate every
   live label among them by binary search. This gives each probe's
   complete cheaper set, so the rank test is free.
3. On a majority of wins predict the cheapest a labels in that chunk
   to be winners. Otherwise predict the dearest a to be losers.
   Contract all predicted winners and delete all predicted losers.
   Contraction works even when the guesses are dependent.

At width below four sort all remaining labels together and use their
exact greedy bits in the minor. Return the accumulated predictions
on real labels. Each round costs O(bm log₂(2b)), and the width drops
to between 3m/4 and 7m/8. Space and structural work are uncharged.

## Why errors do not multiply down a good path

Call a round bad if any retired bit disagrees with **T**. A good
round can be wrong about G. Analyse the process up to the first bad
round, without ever asking the algorithm to detect one.

If all earlier rounds were good, the current minor's greedy bits
differ from T on at most d live labels. Indeed a contraction of a
winner changes no remaining bit. Contracting a loser can only remove
wins, and removes at most one by the rank count. The dual statements
hold for deletion. Whenever the operation could create an error we
have just retired an error, so the count cannot increase. This also
works for a batch by processing its labels one at a time. In particular
if we reach the terminal sort on a good path the result differs from
G on at most 2d labels by the triangle inequality through T.

In one chunk let e be the number of current disagreements with T in
its middle. If a winning vote retires even one benchmark zero on the
cheap side, the whole middle consists of benchmark zeros. Similarly
a losing vote that retires a benchmark one faces a middle of ones.
So a bad vote needs at least two erroneous draws. The three possible
pairs give probability at most 3(2e/m)². Summing over chunks and
using Σ e² ≤ (Σ e)² ≤ d² gives conditional failure probability

    Pr(first bad round now | good history) ≤ 12 d²/m².

At the first failure we may charge all bm remaining positions.
It is the square that makes this affordable. With a single sample
the corresponding estimate could charge order bd at every scale.

For detail, let R be the expected charge divided by b from a good
history, zero if there is never a failure. Always R ≤ m. Above
8d we have R ≤ 24d − 96d²/m by backward induction. The terminal
case above 8d has d = 0. At the next width t ≥ 3m/4 > 6d we may
use the same formula even if t ≤ 8d, since then its right side
is at least 8d. Thus

    R ≤ 12d²/m + 24d − 96d²/t ≤ 24d − 96d²/m

using t ≤ 7m/8. The root expected error is at most 2d + 24bd.

## An exact structural test for the best grouping

Suppose we already have a comparison order P, cheaper to dearer.
For each basis B draw the arcs y → x for all y in B, x outside B
with B−y+x a basis. Add P. Now pack as many vertex-disjoint arcs
x → y as possible, from outsiders to insiders in the same group,
keeping the whole graph acyclic. Skip bases already cyclic.

**The maximum packing size over B equals the worst d over extensions
of P.** This allows choosing a partition minimising the worst error
without any additional comparisons. The search can be exponential.

Indeed the exchange arcs are precisely the requirements for B to
be greedy. Each outsider must follow all other members of its
fundamental circuit. In a fixed order, within-group pairs consisting
of a zero before a one form a bipartite graph. The fewest changes to
prefixes equal the minimum vertex cover size. Every change set must
cover the pairs, and after removing a cover the surviving bits extend
to prefixes. By König's theorem this equals the maximum matching size.
Such a matching adds only forward arcs. Conversely any allowed packing
persists in a topological order of the augmented graph, proving equality.

This differs from [joint seeds](../exchanges/JOINT_SEEDS.md), where
the competing mask is tied to another matroid. Here each group can
choose its best cutoff in hindsight. A limitation is visible on disjoint
parallel pairs. If the grouping splits them into two transversals,
we can make half the pairs elect the first colour and half the
second. List the two labels of each pair consecutively, winner
first, alternating which colour wins. Both strings alternate, so
d is linear. Grouping by pair makes d zero but g linear. Simply
comparing each pair and grouping by the result solves that example.

[Lean](../../LinearMatroid/GroupCuts.lean) checks the minor invariant,
the vote indicator bound, the sum of squares and the width and
expectation inequalities. The sampling argument, algorithm and
packing theorem are written proofs. The
[test oracle](../../scripts/check_group_cuts.py) uses full orders to
check the invariant and compares the packing formula with enumeration
on all four-column two-row binary matrices for two groups of two.
