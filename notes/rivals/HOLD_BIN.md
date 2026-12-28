# Two choices after filtering by span

[Competition under random contractions](RIVALS.md) recovers the
bins of a nested quota system and their order up to reversal.
Relative partner scores suffice even when absolute scores are small.

[Simultaneous packs](../trees/SIMULTANEOUS_PACKS.md) prepare a tree for hidden
comparison requests in O(n log(2+k/δ)) comparisons, sharp for this
guarantee. [Approximate circuit ranks](../trees/NEAR_CIRCUITS.md) use this
to allow extra rank in overlapping groups.

Take the heavier element to maximise, reversing priorities for
minimisation. Both contestants must be individually able to increase
the current rank. Requiring them to be jointly independent would
prevent the final comparison at residual rank one.

Draw two uniformly without replacement from the currently eligible
active labels. Accept the better one, park the other and ignore all
labels now spanned. At the end of a pass put an odd leftover back
with the parked labels and start again. If only one eligible label
remains overall, accept it. Stop at full rank.

This **always produces a basis with at most r comparisons**. Each
comparison increases the independent set size by one. Spanned labels
stay spanned, and the span of the accepted and available labels
together still covers the ground set. Each pass with m active labels
leaves at most ceil(m/2) for the next pass. With lazy rejection of
spanned draws the accepted contestants have the same law. The number
of labels scanned over all passes is linear, counting each independence
test as one operation.

On uniform rank r with 2r labels the first pass is exactly the
[random pair vote](PAIR_VOTE.md), so expected overlap is about 3r/4.
But the rule can have expected overlap **strictly below r/2**, even
on a connected matroid partitioned into two bases. Here is why updating
the span and reshuffling the bin do not fix this.

## How often do local rivals meet?

Partition n labels into groups of size at most six. Set h = ceil(log₂ n).
There are at most h passes with comparisons. During a pass write m for
the active eligible count just before a draw of two. Conditional on
the history and first contestant, the chance of an internal contest
is at most 5/(m−1). In the band

    2^j ≤ m−1 < 2^(j+1)

there are at most 2^j draws of pairs, since m strictly decreases.
Thus the expected number of internal contests over all passes is
at most 5h². This argument allows the span to depend on all outcomes.

## The unobserved identities in the bin

First use a direct sum of t six-label gadgets from [the earlier
example](PAIR_VOTE.md#greedy-completion-can-slip-below-half), plus
two independent singleton summands. Rank is 3t+2. Each gadget has
binary columns 1,2,4,1,3,6 in best-first order. Keep each gadget
consecutive, with the singletons last.

Fix **one** gadget. In a reference process change only its internal
contests to fair coins. Couple to the original until its first
internal contest. The reference process selects a uniformly random
eligible member of this gadget at each local acceptance, conditional
on its previously accepted local labels. Therefore its local answer
has the shuffled greedy law.

To check the conditional assertion, expose counts in the two bins
but hide the identities of the unaccepted eligible gadget labels
within them. Given the exposed history they are uniformly partitioned
between active and parked. An external opponent beats all of them
or none, and internal decisions are fair. Consequently choosing a
local winner reveals a uniform eligible identity. Moving a losing
contestant to the parked bin preserves the uniform partition by
permutation symmetry. On accepting a winner, remove the now spanned
identities. This subset is determined by the new accepted set, and
conditional on the new counts the surviving partition is again
uniform. Resetting the bins preserves this property. No other
summand changes local eligibility. Finally, scanning a uniform
permutation while skipping spanned elements also chooses uniformly
among eligible elements at each acceptance.

This avoids conditioning on *never* meeting an internal opponent,
which could bias the result. The reference has expected overlap
89/60 in this gadget by [kernel enumeration](../../LinearMatroid/PairVote.lean).
The original can exceed it by at most three times the probability
of an internal contest there. Use a separate coupling for each
gadget and sum. By the band bound expected core overlap is at most

    (89/60)t + 15h².

## Keep the example connected

Truncate the sum by one to rank r = 3t+1. This admits two disjoint
bases by appending one singleton to each side of the gadget splits.
The truncation is connected. Any two independent nonloops extend
to an original basis, now a circuit, and parallel labels already
share a circuit. In fact after contracting any independent set
before termination the same argument applies after removing loops.

Until the stopping rank every eligibility test agrees with the
untruncated process. Couple it to run one more acceptance on the
original sum. Truncation only removes a selected label. The true
truncated optimum contains the same three winners per gadget plus
one singleton. Hence expected overlap is at most

    (89/60)t + 15h² + 1 < (3t+1)/2    when t > 900h²+30.

For example t = 2^20 suffices. The gap below half grows linearly.
This limits this particular sampling rule as a basis predictor.
Comparisons in its transcript can still be useful in other ways.

## Choose the arena structurally

Here is a way to handle all these examples with the same rule.
On a rank R problem, join labels occurring together in a circuit
of size **at most R**, then take connected components. Computation
of the groups is free in the comparison model. The matroid equals
the rank R truncation of the direct sum of the restrictions to these
groups. Indeed every dependent set of size at most R already contains
one of the listed circuits. Larger sets violate the cap.

If there is a split, solve the groups and keep the best R local
winners by selection. This is exact since any local loser is spanned
by better local labels. For uniform matroids the groups are singletons,
so use global selection. In the connected construction the groups
have size at most six, so local sorting and one selection suffice.
For the staircase with prefix rank caps i on the first i pairs,
the last pair splits into singletons because any minimal violation
involving either label has size R+1. Repeat on earlier pairs. For
the forward staircase order comparing the private pairs suffices.
For arbitrary weights this yields a tree of quotas. Use the
[offline laminar solver](../heaps/LAMINAR.md) to avoid scanning a long chain
of growing lists. The same structural recursion recovers a quota
tree for any laminar presentation after removing loops. Indeed
proper children of the root and ungrouped singletons cannot be
joined by a circuit of size ≤ R, and restrictions remain laminar.

There is also an intermediate option. Group using only circuits of
size at most k ≤ R. Compute the best k winners of the direct sum.
These are **exactly the first k global winners**, since the two
independence tests agree on every set of size at most k. Contract
those winners and continue. No promise about the remaining weights
is needed. This is profitable when k is large, the groups are easy
and the remaining instance shrinks sufficiently.

A single large group can remain. Even allowing further small-circuit
and global pivot steps has [known limitations](../batches/TWIN_CUTS.md) in this
project. The choice of local opponents there is still open.

[Lean](../../LinearMatroid/HoldBin.lean) checks the pass and comparison
arithmetic, the band count and hazard bound, truncation comparison,
coupling inequality, numerical gap and local independence test. The conditional uniformity
and matroid arguments are written proofs.
